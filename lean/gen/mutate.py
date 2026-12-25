"""Mutation tests: change one number (or one line of a finite check), compile, and expect errors.

Usage, from the root of the Lake project: python -I R/gf96/gen/mutate.py <scratch folder> [name ...]
The changed copies are written to the scratch folder; the files of the project are not touched.
With the word `write` as the first name the changed copies `mut-<name>.lean` are only written, not compiled and
not removed; compile each with `lake env lean` and expect errors."""
import os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TMP = sys.argv[1]; ONLY = sys.argv[2:]
WRITE = ONLY[:1] == ["write"]
if WRITE: ONLY = ONLY[1:]


def first(pattern, repl):
    def f(t):
        s, n = re.subn(pattern, repl, t, count=1, flags=re.S)
        assert n == 1 and s != t, pattern
        return s
    return f


TESTS = [
    ("lock8-plane", "Lock8", "offset of plane 02 on both sides: 9 -> 10",
     lambda t: first(r"⟨-15, -11, 19, -9⟩", "⟨-15, -11, 19, -10⟩")(first(r"⟨15, 11, -19, 9⟩", "⟨15, 11, -19, 10⟩")(t))),
    ("lock8-mark", "Lock8", "one coordinate of the first mark of the first certificate: + 1",
     first(r"(def cert8_1 : List Row :=\n  \[⟨\d+, \d+, \d+, \d+, )(-?\d+)", lambda m: m[1] + str(int(m[2]) + 1))),
    ("lock8-drop", "Lock8", "the last certificate left out", first(r",\s*cert8_127\]", "]")),
    ("lock9-sign", "Lock9", "sign of one weight in certificate 200",
     first(r"(def cert9_200 : List Row :=\n  \[⟨\d+, \d+, \d+, )(\d+)", lambda m: m[1] + "-" + m[2])),
    ("every-cut", "LockEveryN", "offset of the cut: 65 -> 64", first(r"428, -65⟩\],", "428, -64⟩],")),
    ("every-slice", "LockEveryN", "one coordinate of the first mark of the slab: + 1",
     first(r"(def sliceRow0 : Row :=\n  ⟨\d+, \d+, \d+, \d+, )(-?\d+)", lambda m: m[1] + str(int(m[2]) + 1))),
    ("five-pattern", "NoFiveLock", "the second sign pattern left out of the finite check",
     first(r"patOne m s\.1 s\.2\.1 s\.2\.2\.1 s\.2\.2\.2\.1 s\.2\.2\.2\.2 \|\|\s*patThree", "false && patThree")),
    ("every-depth", "LockEveryN", "one coordinate of the first mark lowered by 65/256: + 1",
     first(r"(def sliceRowD0 : Row :=\n  ⟨\d+, \d+, \d+, \d+, )(-?\d+)", lambda m: m[1] + str(int(m[2]) + 1))),
    ("every-corner", "LockEveryN", "one coordinate of the last corner: + 1",
     first(r"(def sliceCorner11 : ℤ × ℤ × ℤ × ℤ :=\n  \(\d+, )(-?\d+)", lambda m: m[1] + str(int(m[2]) + 1))),
    ("touching-apart", "Touching", "the first multiplier of the pair 04: + 1",
     first(r"(def apart8 : [^\n]*\n  \[\(0, 4, \[\()(\d+)", lambda m: m[1] + str(int(m[2]) + 1))),
    ("touching-pair", "Touching", "the pair 01 left out of the pairs that touch",
     first(r"(def touch8 : List Row :=\n  \[)⟨0, 1, [^⟩]*⟩,\s*", lambda m: m[1])),
    ("touching-move", "Touching", "the direction for the removal of body 0 reversed",
     first(r"\(\[1\], -1, 2, -2\)", "([1], 1, -2, 2)")),
]

for name, file, what, change in TESTS:
    if ONLY and name not in ONLY: continue
    t = change(open(os.path.join(HERE, file + ".lean"), encoding="utf8").read())
    path = os.path.join(TMP, "mut-" + name + ".lean")
    open(path, "w", encoding="utf8", newline="\n").write(t)
    if WRITE:
        print(f"{name}: {file}, {what}: written to {path}"); continue
    t0 = time.time()
    r = subprocess.run(["lake", "env", "lean", "-j2", path], capture_output=True, text=True, encoding="utf8",
                       creationflags=getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0))
    errs = [l.split(": error", 1)[1][:110] for l in r.stdout.splitlines() if ": error" in l]
    ax = [l for l in r.stdout.splitlines() if "sorryAx" in l]
    print(f"{name}: {file}, {what}: exit {r.returncode}, {len(errs)} errors, {len(ax)} axiom lines with sorryAx, "
          f"{time.time()-t0:.0f} s: {'BROKEN as expected' if r.returncode and errs else 'NOT BROKEN'}; first error{errs[0] if errs else ' -'}", flush=True)
    os.remove(path)
