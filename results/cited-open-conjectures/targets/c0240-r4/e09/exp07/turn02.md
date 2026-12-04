```python
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np

N, F = 8192, 8191
J = np.arange(N, dtype=np.intp)
def rot(x, k):
    return ((x << k) | (x >> (13-k))) & F
def reps(lo, hi):
    return [x for x in range(N) if lo <= x.bit_count() <= hi
            and all(x <= rot(x,i) for i in range(1,13))]

pc = np.array([x.bit_count() for x in range(N)], dtype=np.uint8)
lines = [rot(523,i) for i in range(13)]  # 523 = 2^9 + 2^3 + 2 + 1
assert all((x & y).bit_count() == 1 for i,x in enumerate(lines) for y in lines[:i])
has = np.array([any(x & l == l for l in lines) for x in range(N)])
free = ~has & ~has[::-1]
assert set(pc[free]) == {6,7}
six = J[free & (pc == 6)]
seven = F ^ six
adj = [list(map(int,np.flatnonzero((x & six) == 0))) for x in six]
remaining = set(range(len(six)))
components = []
while remaining:
    v = remaining.pop()
    color = {v:0}
    stack = [v]
    bip = True
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in color:
                color[v] = 1-color[u]
                remaining.remove(v)
                stack.append(v)
            elif color[v] == color[u]:
                bip = False
    components.append((len(color),bip))
minimal = [int(x) for x in J[~has[::-1]] if all(
    has[F ^ (int(x) ^ (1<<i))] for i in range(13) if int(x)>>i&1)]
print("free sixes",len(six),"degree distribution",Counter(map(len,adj)),
      "components",Counter(components),"minimal blockers",
      Counter(x.bit_count() for x in minimal),flush=True)

def unions(xs):
    a = np.asarray(xs,dtype=np.uint32)
    u = np.zeros((len(a),N),dtype=np.uint16)
    for i in range(13):
        b = 1<<i
        u[:,b:2*b] = u[:,:b] | (((a<<i | a>>(13-i))&F)[:,None])
    return u

cs = [1] + [1 | 1<<d for d in range(1,7)]
cu = dict(zip(cs,unions(cs)))
cu1 = dict(zip(cs,unions([rot(c,1) for c in cs])))
ar, er = reps(3,13), reps(0,3)
pow2 = np.array([1<<k for k in range(27)],dtype=np.int32)
summary = defaultdict(Counter)
top = {}
lbtop = {}

def run(aa, u, c, e):
    j,k = J & (F^e), J & e
    if not e:
        w = pow2[26-pc[u]-pc[cu[c]]]
    else:
        w = pow2[26-pc[u[:,j] | cu1[c][k]]-pc[u[:,k] | cu[c][j]]]
    w = np.ascontiguousarray(w)
    for i in range(13):
        q = w.reshape(len(aa),-1,2,1<<i)
        q[:,:,0] -= q[:,:,1]
    assert w.min() >= 0 and np.all(w.sum(1) == 1<<26)
    target = np.array([1<<(26-a.bit_count()-c.bit_count()) for a in aa])
    assert np.all(w[:,1::2].sum(1) == target)
    line = w[:,has].sum(1)
    base = line + w[:,seven].sum(1)
    gain = w[:,six] - w[:,seven]
    upper = base + np.maximum(gain,0).sum(1)
    for h,a in enumerate(aa):
        if (a,c,e) == (F,1,0):
            continue
        key = (e.bit_count(),c.bit_count())
        t,b,ub = map(int,(target[h],base[h],upper[h]))
        g = gain[h]
        rr = Fraction(ub,t)
        cnt = summary[key]
        cnt["cases"] += 1
        cnt["upper>=target"] += (ub>=t)
        cnt["upper>target"] += (ub>t)
        cnt["upper==base"] += (ub==b)
        if key not in top or rr > top[key][0]:
            top[key] = (rr,a,c,e,b,ub,t,int(line[h]),int((g>0).sum()))
        if key not in lbtop or rr > lbtop[key][0]:
            chosen = []
            for v in sorted(np.flatnonzero(g>0),key=lambda v:-int(g[v])):
                if all(six[v]&six[z] for z in chosen):
                    chosen.append(v)
            val = b + sum(int(g[v]) for v in chosen)
            cert = (Fraction(val,t),a,c,e,val,ub,t,int(line[h]))
            if key not in lbtop or cert[0] > lbtop[key][0]:
                lbtop[key] = cert
            if val > t:
                selected = set(map(int,J[has & (w[h]>0)]))
                ids = set(chosen)
                for v in range(len(six)):
                    x = int(six[v] if v in ids else seven[v])
                    if w[h,x]:
                        selected.add(x)
                assert all(x&y for x in selected for y in selected)
                assert sum(int(w[h,x]) for x in selected) == val
                print("WIN A,C,E,size,target",a,c,e,val,t)
                print("positive (profile,weight)",[(x,int(w[h,x])) for x in sorted(selected)])
                raise SystemExit

for start in range(0,len(ar),32):
    aa = ar[start:start+32]
    u = unions(aa)
    for c in cs:
        run(aa,u,c,0)
u = unions([F])
for e in er:
    if e:
        for c in cs:
            run([F],u,c,e)
for key in sorted(summary):
    print(key,dict(summary[key]),"highest upper (ratio,A,C,E,base,upper,target,line,#gains)",top[key],
          "best feasible (ratio,A,C,E,size,upper,target,line)",lbtop[key],flush=True)
```
