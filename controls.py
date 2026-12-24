"""Controls: altered copies of the data files, written to a temporary folder, on which check_lock.py and check_slices.py must
report REJECTED. The unaltered files are checked first and must be accepted.
Usage: python controls.py"""
import copy, json, os, subprocess, sys, tempfile
load = lambda name: json.load(open('data/'+name+'.json'))
def answer(tmp, program, *data):
    names = []
    for k, d in enumerate(data):
        names.append(os.path.join(tmp, '%d.json' % k))
        with open(names[-1], 'w') as fh: json.dump(d, fh)
    out = subprocess.run([sys.executable, program]+names, capture_output=True, text=True).stdout.strip().splitlines()
    return out[-1] if out else 'NO ANSWER'

def row(e): return e['certificates'][4][0]
def plane_raised(e): e['planes'][row(e)[0]][3] += 1
def plane_reversed(e): e['planes'][row(e)[0]] = [-x for x in e['planes'][row(e)[0]]]
def mark_off(e): row(e)[2] += 1
def mark_shifted(e):    # in the plane of the contact, by a small vector: the balance of the moments is lost
    a, b, c, _ = e['planes'][row(e)[0]]
    for r in e['certificates'][4]:    # room for a small step
        for t in range(1, 5): r[t] *= 1000
    row(e)[2] += b; row(e)[3] -= a
def weight_doubled(e):
    for t in range(1, 5): row(e)[t] *= 2
def weight_negative(e):
    for t in range(1, 5): row(e)[t] *= -1
def contact_out(e): e['certificates'][4].pop()
def certificate_empty(e): e['certificates'][4] = []
def certificate_missing(e): e['certificates'].pop()
def other_split(e): e['certificates'][4] = e['certificates'][5]
def cut_deeper(e): e['cuts'][0][4] -= 20
CASES = (('a plane raised by 1', plane_raised), ('a plane reversed', plane_reversed), ('a mark moved off its plane', mark_off), ('a mark moved in its plane', mark_shifted),
         ('a weight doubled', weight_doubled), ('a weight negative', weight_negative), ('a contact left out', contact_out), ('a certificate empty', certificate_empty),
         ('a certificate missing', certificate_missing), ('the certificate of another split', other_split))
wrong = accepted = total = 0
def report(what, text, must_reject=True):
    global wrong, accepted, total
    print('  ', what, '->', text, flush=True)
    if must_reject: total += 1; wrong += not text.startswith('REJECTED')
    else: accepted += text.startswith('VERIFIED')
with tempfile.TemporaryDirectory() as tmp:
    for name in ('eight_bodies', 'nine_bodies', 'nine_bodies_cut', 'thirteen_bodies'):
        d = load(name); print('check_lock.py,', name); report('unaltered', answer(tmp, 'check_lock.py', d), False)
        for what, change in CASES+((('the cut 20 deeper', cut_deeper),) if name == 'nine_bodies_cut' else ()):
            e = {**d, 'planes': copy.deepcopy(d['planes']), 'cuts': copy.deepcopy(d.get('cuts', [])), 'certificates': list(d['certificates'])}
            e['certificates'][4] = copy.deepcopy(e['certificates'][4]); change(e); report(what, answer(tmp, 'check_lock.py', e))
    b = load('nine_bodies_cut'); s = load('slices'); print('check_slices.py'); report('unaltered', answer(tmp, 'check_slices.py', b, s), False)
    def slices(what, change):
        c, t = copy.deepcopy(b), copy.deepcopy(s); change(c, t); report(what, answer(tmp, 'check_slices.py', c, t))
    slices('a weight changed', lambda c, t: t['weights'].update({'4': '17'}))
    slices('a mark moved', lambda c, t: t['marks'].update({'6': ['157/990', '-421/2970', '-17/990']}))
    slices('slabs four times as deep (s0 = 65/64)', lambda c, t: t.update(s0='65/64'))
    slices('slabs 32 times as deep (s0 = 65/8)', lambda c, t: t.update(s0='65/8'))
    slices('lambda raised by 1', lambda c, t: t.update(h=66))
    slices('the plane between bodies 1 and 4 raised by 1', lambda c, t: c['planes'][10].__setitem__(3, c['planes'][10][3]+1))
    slices('the cut moved', lambda c, t: c['cuts'][0].__setitem__(4, -64))
print('unaltered data accepted:', accepted, 'of 5; altered data rejected:', total-wrong, 'of', total)
