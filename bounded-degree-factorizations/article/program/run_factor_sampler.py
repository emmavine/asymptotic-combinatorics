"""Driver for factor_sampler.cpp (Table 4 of the article, and checks against exact values).

Reproducible: fixed seed per case (12345 + index), fixed numbers of paths.
delta = log R - log Phi - sum_i u(d_i)/N ; 'nocorr' = log R - log Phi (without the u-term).
The last colour is never sampled (it is the remaining graph), so degrees are listed with the
largest last. Exact recursion (paths = 0) is used where it is fast.
Build: g++ -O2 -std=c++17 -o factor_sampler factor_sampler.cpp
Run:  python run_factor_sampler.py  (about three minutes in total; each case under one minute)
"""
import subprocess, sys, os, re, time

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, "factor_sampler.exe" if os.name == "nt" else "factor_sampler")

CASES = [  # (N, degrees, paths)
    # validation against exact values
    (5, [2, 2], 0), (7, [2, 2, 2], 0), (6, [1, 2, 2], 0), (6, [1, 1, 1, 2], 0),
    (8, [1, 2, 2, 2], 0), (8, [1, 3, 3], 0), (8, [3, 4], 0), (8, [1, 1, 1, 4], 0),
    (9, [2, 2, 4], 4000), (9, [2, 6], 4000), (9, [2, 2, 2, 2], 4000),
    # family A: one perfect matching + 2-factors
    (10, [1, 2, 2, 2, 2], 4000), (12, [1, 2, 2, 2, 2, 2], 2000), (14, [1, 2, 2, 2, 2, 2, 2], 1500),
    # family D: about half the degree in perfect matchings, half in 2-factors
    (8, [1, 1, 1, 2, 2], 4000), (10, [1, 1, 1, 1, 1, 2, 2], 4000),
    (12, [1, 1, 1, 1, 1, 2, 2, 2], 2000), (14, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2], 1500),
    # three or more distinct degrees
    (10, [1, 1, 1, 3, 3], 3000), (10, [2, 3, 4], 2000), (10, [1, 4, 4], 2000), (10, [3, 3, 3], 2000),
    (11, [2, 2, 6], 2000), (11, [2, 8], 2000), (11, [2, 2, 2, 2, 2], 1000),
    (12, [1, 1, 3, 3, 3], 200), (12, [1, 1, 1, 1, 1, 1, 1, 4], 1000),
    (13, [2, 2, 2, 2, 2, 2], 1000),
]

def run(N, degs, paths, seed):
    cmd = [EXE, str(seed), str(paths), str(N)] + [str(d) for d in degs]
    t = time.time()
    out = subprocess.run(cmd, capture_output=True, text=True, timeout=900).stdout.strip()
    return out, time.time() - t

def main():
    rows = []
    for i, (N, degs, paths) in enumerate(CASES):
        out, dt = run(N, degs, paths, 12345 + i)
        m = dict(re.findall(r"(?:^|\s)([\w*]+)=([-\d.]+)", out))  # keys: delta, N*delta, ...
        nocorr = float(m["delta"]) + float(m["corr"])
        line = (f"| {N} | {','.join(map(str, degs))} | {'exact' if paths == 0 else paths} | "
                f"{float(m['corr']):+.4f} | {nocorr:+.4f} | {float(m['delta']):+.4f} | "
                f"{float(m['se']):.4f} | {N*float(m['delta']):+.3f} | {dt:.0f}s |")
        print(line, flush=True)
        rows.append(line)
    with open(os.path.join(HERE, "output", "factor_sampler_results.md"), "w", encoding="utf-8") as f:
        f.write("| N | degrees | runs | sum u/N | log(R/Phi) | eps_num | standard error | N eps_num | time |\n")
        f.write("|---:|---|---:|---:|---:|---:|---:|---:|---:|\n")
        f.write("\n".join(rows) + "\n")

if __name__ == "__main__":
    main()
