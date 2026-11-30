import sys, json, time
from multiprocessing import Pool
from run_search import load_models
def work(args):
    path, N, B, n0 = args
    from cypari import pari
    import run_search
    for p in (7, 11, 13, 5, 17, 19, 23):
        if N % p == 0: continue
        n = max(2, round(__import__('math').log(n0) / __import__('math').log(p)))
        try:
            t = time.time(); spec, pts, ncl, ntest, depth, dt = run_search.run(path, N, p, n, B)
            return dict(N=N, p=p, n=n, B=B, special=spec, npts=len(pts), pts=pts, classes=ncl, tested=ntest, depth=depth, secs=round(dt, 1))
        except Exception as e:
            msg = str(e)
            if 'not a smooth point' in msg: continue
            return dict(N=N, p=p, error=msg[:200])
    return dict(N=N, error='no good prime')
if __name__ == "__main__":
    path, B, n0, nproc = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    names, models = load_models(path)
    Ns = sorted(models) if len(sys.argv) < 6 else [int(x) for x in sys.argv[5].split(',')]
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, [(path, N, B, n0) for N in Ns]):
            print(json.dumps(r), flush=True)
