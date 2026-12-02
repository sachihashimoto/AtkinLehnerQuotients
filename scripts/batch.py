#!/usr/bin/env python3
"""
Runs the certified point search of scripts/run_search.py over every level of a
committed models file (or a chosen list of levels), in a pool of NPROC processes.

For each level it tries the primes 7, 11, 13, 5, 17, 19, 23 not dividing N in
turn, moving on when the model is singular mod p, with n chosen so that p^n is
close to N0.  Prints one JSON object per level to stdout, in order of
completion: N, p, n, B, special (the committed special_points count), npts, pts,
classes, tested, depth, secs; or N and error.

Needs: cypari.
Usage, from the repo root:
    python3 scripts/batch.py MODELS_FILE B N0 NPROC [N1,N2,...]
    python3 scripts/batch.py data/genus5_models.m 1000000 100000 8
"""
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
