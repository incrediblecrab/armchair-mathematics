```python
from pathlib import Path
import sys

work = Path("/home/runner/work/_temp/w/macdonald_chambers_o1bu_wmv")
sys.path.insert(0, str(work))
(work / "chambers.py").write_text(r'''
from pathlib import Path
from time import monotonic
from math import comb
from collections import Counter
import json
import numpy as np
from pieri import ROOT, LIMIT, parts, dom, load

def quotient(M, n, k, mass):
    Q, L = (z-1 for z in M.shape)
    D = Q*k + L
    # After j partial sums, each numerator coefficient is multiplied by
    # at most C(D+j-1,j-1). This bounds every intermediate, not just A.
    narrow = mass * comb(D+n-1, n-1) <= LIMIT
    a = np.zeros(D+1, dtype=np.int64 if narrow else object)
    for i, row in enumerate(M):
        a[i*k:i*k+L+1] += row
    for _ in range(n):
        np.cumsum(a, out=a)
    assert D >= n-1 and not np.any(a[-n:]), ("nonexact division", n, k)
    return a

def checkpair(full, n, w, p, stats, flags, witnesses, samples):
    ii,jj = full.nonzero()
    assert len(ii)
    Q,L = int(ii.max()), int(jj.max())
    M = full[:Q+1,:L+1]
    mass = sum(abs(int(c)) for c in M[ii,jj])
    H = Q+1
    stats["pairs"] += 1
    stats["max_L"] = max(stats["max_L"], L)

    for k in range(1,L+1):
        a = quotient(M,n,k,mass)
        pos = np.flatnonzero(a>0)
        neg = np.flatnonzero(a<0)
        stats["finite_k"] += 1
        stats["finite_positive_coefficients"] += len(pos)
        stats["finite_negative_coefficients"] += len(neg)
        if len(neg) and len(witnesses)<10:
            d = int(neg[0])
            witnesses.append((w,p,k,d,int(a[d])))
        if len(pos) and len(pos) != int(pos[-1]-pos[0]+1):
            stats["finite_nongapless"] += 1

    # For k=L+1+s, s=0,...,n-1, get ALL the samples for both types
    # of chamber by exact division. This includes r=0 and h=Q.
    rows = []
    for s in range(n):
        k = L+1+s
        a = quotient(M,n,k,mass)
        z = np.zeros(H*k,dtype=a.dtype)
        z[:len(a)] = a
        rows.append(z.reshape(H,k))
        if np.any(a<0) and len(witnesses)<10:
            d = int(np.flatnonzero(a<0)[0])
            witnesses.append((w,p,k,d,int(a[d])))

    # Exact division at n distinct k also proves the fully activated
    # tail vanishes identically: sum b_ij C(d-ki-j+n-1,n-1) is a
    # polynomial in d,k of degree <= n-1, identically zero in d at
    # each of those k.
    stats["tail_identities"] += 1

    bound = max(max(abs(int(a.min())),abs(int(a.max()))) for a in rows)
    dtype = np.int64 if bound*(1 << (n-1)) <= LIMIT else object
    rows = [np.asarray(a,dtype=dtype) for a in rows]
    fixed = np.stack([a[:,:L] for a in rows])
    fixed_nz = np.zeros((H,L),dtype=bool)
    interior_nz = np.zeros(H,dtype=bool)
    interior = np.zeros((n,n,H),dtype=dtype)
    for x in range(n):
        for y in range(n-x):
            interior[x,y] = rows[x+y][:,L+x]

    def inspect(c, tag, order):
        stats["newton_entries"] += c.size
        mask = c<0
        count = int(np.count_nonzero(mask))
        if count:
            stats["negative_newton_entries"] += count
            for index in np.argwhere(mask)[:max(0,20-len(flags))]:
                idx = tuple(map(int,index))
                flags.append((w,p,L,tag,idx,order,int(c[idx])))

    stats["chambers"] += H*(L+1)
    stats["positive_constants"] += int(np.count_nonzero(fixed[0]>0))
    stats["positive_constants"] += int(np.count_nonzero(interior[0,0]>0))
    example = w==(5,3,2,1) and p==(3,3,2,2,1)
    vector = []
    for j in range(n):
        c = fixed[0]
        inspect(c,"fixed-r",(j,))
        fixed_nz |= c!=0
        if example: vector.append(int(c[5,0]))
        if j+1<n: fixed = np.diff(fixed,axis=0)
    if example:
        assert sum(c*comb(1009-L-1,j) for j,c in enumerate(vector)) == 6243628771018025
        samples.append({"w":w,"p":p,"L":L,"h":5,"r":0,"Newton":vector})

    # x=r-L, y=k-1-r. Only x+y<=n-1 is used for the Newton transform.
    for b in range(n):
        line = interior[:n-b,0,:]
        for a in range(n-b):
            c = line[0]
            inspect(c,"interior",(a,b))
            interior_nz |= c!=0
            assert c[Q]==0, ("fully activated last chamber",w,p,a,b)
            if a+b+1<n: line = np.diff(line,axis=0)
        if b+1<n: interior = np.diff(interior,axis=1)
    stats["zero_chambers"] += int(np.count_nonzero(~fixed_nz)) + int(np.count_nonzero(~interior_nz))

def run(n, budget=235):
    start = monotonic()
    B = load(n)
    ps = parts(n)
    totals,flags,witnesses,samples = Counter(),[],[],[]
    completed = 0
    for wi,w in enumerate(ps):
        path = ROOT/f"cert_v1_n{n}_row{wi}.json"
        if path.exists():
            st,fl,ws,sa = json.loads(path.read_text())
        else:
            st,fl,ws,sa = Counter(),[],[],[]
            for pi,p in enumerate(ps):
                if p!=w and dom(w,p):
                    checkpair(B[w][pi],n,w,p,st,fl,ws,sa)
            tmp = path.with_suffix(".tmp")
            tmp.write_text(json.dumps([st,fl,ws,sa]))
            tmp.replace(path)
        peak = max(totals["max_L"],st.get("max_L",0))
        totals.update(st)
        totals["max_L"] = peak
        flags.extend(fl)
        witnesses.extend(ws)
        samples.extend(sa)
        completed += 1
        if completed%10==0 or completed==len(ps):
            print("n",n,"rows",completed,"/",len(ps),"pairs",totals["pairs"],
                  "negative differences",totals["negative_newton_entries"],
                  "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>budget or witnesses: break
    print("SIZE",n,"ROWS",completed,"OF",len(ps),dict(totals),flush=True)
    print("NEGATIVE DIFFERENCE EXAMPLES",flags[:5],"ACTUAL NEGATIVES",witnesses[:5],
          "BOUNDARY EXAMPLE",samples,flush=True)
    return completed==len(ps) and not flags and not witnesses
''')
import chambers
chambers.run(11)
```
