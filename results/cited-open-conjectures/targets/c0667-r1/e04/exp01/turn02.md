```python
import sys, pathlib, pickle, time, collections
work = pathlib.Path("/tmp/nodal_edge_eph28eun")
sys.path.insert(0, str(work))
import edgecalc as E

with (work/"bounds.pkl").open("rb") as fp:
    U,best = pickle.load(fp)
with (work/"pool13.pkl").open("rb") as fp:
    pool = pickle.load(fp)

def sign_at(f,p):
    # Sign of P(p/S) for p>0, ignoring its positive power-of-x factor.
    c = E.coeff(f)
    v = c[0]
    y = p*p
    for j in range(1,len(c)):
        v = v*y + (c[j] << (76*j))
    return v

expected = {14:32973,15:87811,16:235381,17:634847}
for h in range(14,18):
    start = time.monotonic()
    ns = [n for n in U if 2*h <= n]
    umax = max(U[n] for n in ns)
    surv, rows = [], []
    counts = collections.Counter()
    total = 0
    for f,d,w in E.generate(h,pool):
        total += 1
        if h < 17:
            rows.append((f,d,w))
        a,b = E.radius(f)
        ext = f + E.T*d
        # If negative, the monic extension polynomial has a root above
        # (b+umax)/S, which is already at least rho(H)+umax/S.
        if sign_at(ext,b+umax) < 0:
            continue
        c,e = E.radius(ext)
        if c-b > umax:
            continue
        surv.append((f,d,w,a,b,c,e))
        for n in ns:
            if c-b <= U[n]:
                counts[n] += 1
    assert total == expected[h]
    if h < 17:
        pool[h] = rows
        with (work/f"poolonly{h}.pkl").open("wb") as fp:
            pickle.dump(rows,fp)
    with (work/f"small{h}.pkl").open("wb") as fp:
        pickle.dump(surv,fp)
    print("smaller order",h,"enumerated",total,"surviving (n,count)",
          sorted(counts.items()),"seconds",round(time.monotonic()-start,1),flush=True)

for n in sorted(U):
    splits=[]
    for h in range(1,n//2+1):
        with (work/f"small{h}.pkl").open("rb") as fp:
            rows=pickle.load(fp)
        count=sum(c-b<=U[n] for f,d,w,a,b,c,e in rows)
        if count:
            splits.append((h,n-h,count))
    print("n",n,"only remaining splits (small,partner,small rooted types)",splits)
```
