"""Recompute every exact value of Tables 3, 5 and 6 of the article with count_factorizations.

Usage:  python reproduce_exact_tables.py PATH_TO_count_factorizations_EXECUTABLE
For each list, all colours but one of largest degree are tracked, and the last one is the
complement of their union; for the lists in TRACK_ALL every colour is tracked, which is
much faster there (17 s instead of more than 10 min for 1,2^5 at N=12).  Prints N, the list, R, the correction (1/N) sum u(d_i),
log(R/Phi), eps_num = log(R/Phi) - (1/N) sum u(d_i), N*eps_num and the running time.
Deterministic; no random numbers.
"""
import re, subprocess, sys, time

TABLE3 = [  # (N, degrees): Table 3 of the article (one row per list)
    (5, [2, 2]), (6, [1] * 5), (6, [1, 1, 1, 2]), (6, [1, 2, 2]), (7, [2, 2, 2]),
    (8, [1] * 7), (8, [1, 1, 1, 2, 2]), (8, [1, 1, 1, 4]), (8, [1, 2, 2, 2]), (8, [1, 3, 3]),
    (8, [2, 2, 3]), (8, [3, 4]), (9, [2] * 4), (9, [2, 2, 4]), (9, [2, 6]), (9, [4, 4]),
    (10, [1] * 5 + [2, 2]), (10, [1, 1, 1, 2, 2, 2]), (10, [1, 1, 1, 3, 3]), (10, [1, 2, 2, 2, 2]),
    (10, [1, 2, 3, 3]), (10, [1, 4, 4]), (10, [2, 2, 2, 3]), (10, [2, 3, 4]), (10, [3, 3, 3]),
    (11, [2] * 5), (11, [2, 2, 2, 4]), (11, [2, 2, 6]), (11, [2, 4, 4]), (11, [2, 8]),
    (12, [1, 1, 3, 3, 3]), (12, [1, 2, 2, 2, 2, 2]), (12, [1, 2, 4, 4]), (12, [2, 2, 2, 2, 3]),
    (12, [2, 3, 3, 3]), (12, [3, 4, 4]), (13, [2, 2, 4, 4]), (13, [4, 4, 4]), (14, [1, 4, 4, 4]),
]
TABLE5 = [  # Table 5: one large degree
    (10, [1, 1, 1, 1, 5]), (10, [1, 1, 1, 6]), (10, [1, 1, 7]),
    (12, [1] * 5 + [6]), (12, [1, 1, 1, 1, 7]), (12, [1, 1, 1, 8]), (12, [1, 1, 2, 2, 5]),
    (12, [1, 2, 3, 5]), (12, [2, 2, 7]), (12, [1, 2, 8]), (13, [2, 2, 2, 6]), (13, [2, 4, 6]),
    (13, [2, 2, 8]), (14, [1] * 6 + [7]), (14, [1] * 5 + [8]), (14, [1, 1, 1, 1, 9]),
    (14, [1, 1, 2, 2, 7]),
]
TABLE6 = [  # Table 6: two large degrees
    (12, [1, 1, 1, 4, 4]), (12, [1] * 5 + [3, 3]), (12, [1, 1, 1, 3, 5]),
    (14, [1, 1, 1, 5, 5]), (14, [1, 1, 1, 4, 6]), (14, [1, 1, 1, 1, 4, 5]),
]


TRACK_ALL = {(12, (1, 2, 2, 2, 2, 2))}


def run(exe, N, degs):
    degs = sorted(degs)
    tracked = degs if (N, tuple(degs)) in TRACK_ALL else degs[:-1]
    t0 = time.time()
    out = subprocess.run([exe, str(N)] + [str(d) for d in tracked], capture_output=True, text=True).stdout
    dt = time.time() - t0
    m = re.search(r"R=(\d+)\s+sum u/N=(\S+)\s+log\(R/Phi\)=(\S+)\s+eps=(\S+)\s+N\*eps=(\S+)", out)
    if not m:
        return "%d %s : %s" % (N, degs, out.strip())
    return "%3d  %-22s R=%-30s  sum u/N=%s  log(R/Phi)=%s  eps=%s  N*eps=%s  (%.1f s)" % (
        (N, ",".join(map(str, degs))) + m.groups() + (dt,))


if __name__ == "__main__":
    exe = sys.argv[1]
    for name, rows in (("Table 3", TABLE3), ("Table 5", TABLE5), ("Table 6", TABLE6)):
        print(name, flush=True)
        for N, degs in rows:
            print(run(exe, N, degs), flush=True)
