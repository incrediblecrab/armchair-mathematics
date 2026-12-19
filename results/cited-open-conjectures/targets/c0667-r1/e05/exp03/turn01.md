```python
import os, tempfile, time, pickle
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="comet_edge_"))
src = r'''
import math, time
from functools import lru_cache
from collections import defaultdict
import networkx as nx
import numpy as np

BITS = 40
S = 1 << BITS
W = 20
MASK = (1 << W) - 1

# A rooted code is its balanced-parentheses word, with sorted child words.
# P and D pack the unsigned matching numbers into base 2^20 digits.
# There are at most 2^17 edge subsets, so no digit can carry.
def forms(g):
    adj = [list(g[i]) for i in range(len(g))]
    @lru_cache(None)
    def msg(v, parent):
        ch = [msg(u,v) for u in adj[v] if u != parent]
        if not ch:
            return 2,1,1
        if len(ch) == 1:
            c,p,d = ch[0]
            return ((1 << c.bit_length()) | c) << 1, p+(d << W), p
        d = math.prod(z[1] for z in ch)
        p = d + (sum(e*(d//b) for _,b,e in ch) << W)
        c = 1
        for a,b,e in sorted(ch):
            c = (c << a.bit_length()) | a
        return c << 1,p,d
    rows = [msg(v,-1) for v in range(len(g))]
    msg.cache_clear()
    return rows[0][1], {c:d for c,p,d in rows}

def decode(c):
    g = nx.Graph()
    stack = []
    for b in bin(c)[2:]:
        if b == '1':
            v = len(g)
            g.add_node(v)
            if stack:
                g.add_edge(stack[-1],v)
            stack.append(v)
        else:
            stack.pop()
    assert not stack
    return g

def coeff(p,h):
    return [((-1)**j)*((p >> (W*j)) & MASK) for j in range(h//2+1)]

def scaled(c):
    return [v << (2*BITS*j) for j,v in enumerate(c)]

def ev(c,t):
    v = c[0]
    for a in c[1:]:
        v = v*t+a
    return v

def at(c,h,m):
    return ev(c,m*m)*(m if h%2 else 1)

def one_above(c,t):
    # Taylor coefficients of Q(t+X), obtained by synthetic division.
    b = c.copy()
    rem = []
    while len(b)>1:
        for i in range(1,len(b)):
            b[i] += t*b[i-1]
        rem.append(b.pop())
    return rem[0]<0 and all(v>0 for v in rem[1:]) and b[0]>0

def primitive(a):
    i = 0
    while i<len(a) and not a[i]:
        i += 1
    a = a[i:]
    if a:
        d = math.gcd(*a)
        if a[0]<0:
            d = -d
        a = [v//d for v in a]
    return a

def gcdpoly(a,b):
    a,b = primitive(a),primitive(b)
    while b:
        while len(a)>=len(b):
            x,y = a[0],b[0]
            a = primitive([y*a[i]-(x*b[i] if i<len(b) else 0)
                           for i in range(1,len(a))])
        a,b = b,a
    return a

def same_radius(p,q,h,m):
    c = scaled(gcdpoly(coeff(p,h), coeff(q,h)))
    lo,hi = ev(c,m*m),ev(c,(m+1)**2)
    return lo==0 or lo*hi<0

def scan(h, deadline):
    start = time.monotonic()
    # Theorem 3.1 gives G_(2h) <= 1/M. Use B=4/M to also retain near misses.
    M = max((k-1)**(h-k-1) for k in range(3,h))
    step = (4*S+M-1)//M
    data = {}
    nt = 0
    for g in nx.nonisomorphic_trees(h):
        nt += 1
        if nt%1024==0 and time.monotonic()>deadline:
            print("partial, not counted:",h,nt,flush=True)
            return
        p,roots = forms(g)
        row = data.get(p)
        if row is None:
            c = scaled(coeff(p,h))
            # Floating point only proposes a grid cell; all decisions use integers.
            m = int(S*np.linalg.eigvalsh(nx.to_numpy_array(g))[-1])
            seed = m
            while at(c,h,m)>0:
                m -= 1
                assert seed-m < 100
            while at(c,h,m+1)<=0:
                m += 1
                assert m-seed < 100
            a,b = m-step,m+1+step
            assert one_above(c,a*a) and at(c,h,m)<=0<at(c,h,m+1)
            row = data[p] = [m,at(c,h,a),at(c,h,b),0,0,[],[]]
        m,pl,pu = row[:3]
        a,b = m-step,m+1+step
        dirty = []
        for rc,d in roots.items():
            dc = scaled(coeff(d,h-1))
            if pu-S*at(dc,h-1,b)>=0 or pl+S*at(dc,h-1,a)<=0:
                dirty.append(rc)
        z = len(roots)
        row[3] += z
        row[4] += z*(z+1)//2
        row[5].append(min(roots))
        row[6].extend(dirty)

    cells = defaultdict(list)
    for p,row in data.items():
        cells[row[0]].append(p)
    nr = joins = same_tree = buckets = gcd_checks = 0
    retained = []
    for m,ps in cells.items():
        groups = []
        for p in ps:
            for grp in groups:
                gcd_checks += 1
                if same_radius(grp[0],p,h,m):
                    grp.append(p)
                    break
            else:
                groups.append([p])
        for grp in groups:
            buckets += 1
            r = sum(data[p][3] for p in grp)
            nr += r
            joins += r*(r+1)//2
            same_tree += sum(data[p][4] for p in grp)
            dirty = [rc for p in grp for rc in data[p][6]]
            if dirty:
                trees = [tc for p in grp for tc in data[p][5]]
                retained.append((m,trees,dirty,r))
    bad = sum(len(d) for _,_,d,_ in retained)
    todo = sum(len(d)*(2*r-len(d)+1)//2 for _,_,d,r in retained)
    print(dict(h=h,n=2*h,M=M,unrooted=nt,rooted=nr,distinct_P=len(data),
               exact_radii=buckets,gcd_checks=gcd_checks,unordered_joins=joins,
               distinct_rootings_same_tree=same_tree-nr,
               nonisomorphic_limbs=joins-same_tree,exceptional_roots=bad,
               exceptional_buckets=len(retained),pairs_requiring_second_stage=todo,
               seconds=round(time.monotonic()-start,2)),flush=True)
    return M,retained
'''
(work/"edge.py").write_text(src)
exec(src)
print("workspace", work, flush=True)
deadline = time.monotonic()+250
for h in (15,16,17,18):
    result = scan(h,deadline)
    if result is None:
        break
    with (work/f"h{h}.pkl").open("wb") as f:
        pickle.dump(result,f)
    print("bucket sizes (rooted types, exceptional types):",
          [(r,len(d)) for _,_,d,r in result[1]][:70],flush=True)
```
