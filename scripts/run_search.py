import os, re, sys, time
from cypari import pari
pari.allocatemem(2*10**9)
def load_models(path):
    s = open(path).read()
    names = re.search(r'P<([^>]*)>', s).group(1).replace(' ', '').split(',')
    out = {}
    for m in re.finditer(r'models\[(\d+)\] := rec<.*?special_points := (\d+), curve := Curve\(P, \[(.*?)\]\) >;', s, re.S):
        out[int(m.group(1))] = (int(m.group(2)), ' '.join(m.group(3).split()))
    return names, out
def run(path, N, p, n, B):
    names, models = load_models(path)
    spec, polys = models[N]
    pari(f"vars=[{','.join(names)}]; g={len(names)}; F=[{polys}];")
    pari('read("' + os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lattice_search.gp') + '")'); pari("setupcurve()")
    t = time.time()
    r = pari(f"search({p},{n},{B})")
    return spec, [list(map(int, v)) for v in r[0]], int(r[1]), int(r[2]), int(r[3]), time.time() - t
if __name__ == "__main__":
    path, N, p, n, B = sys.argv[1], *map(int, sys.argv[2:6])
    spec, pts, ncl, ntest, box, dt = run(path, N, p, n, B)
    print(f"N={N} p={p} n={n} B={B}: {len(pts)} points (special: {spec}); classes {ncl}, vectors tested {ntest}, max depth {box}, {dt:.1f}s")
    for v in pts: print("  ", v, "height", max(map(abs, v)))
