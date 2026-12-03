```python
from collections import Counter
from functools import lru_cache
import numpy as np

E = (1, 1, 1)
abc = "abc"
L = 24
A = ((2,-1,-1), (-3,2,-3), (-1,-1,2))
def s(i, v):
    a,b,c = v
    if i == 0: return -a,b+3*a,c+a
    if i == 1: return a+b,-b,c+b
    return a+c,b+3*c,-c
def elt(w):
    v = E
    for ch in reversed(w):
        v = s(abc.index(ch),v)
    return v
def red(v):
    out = []
    while v != E:
        i = 0 if v[0]<0 else 1 if v[1]<0 else 2
        assert v[i]<0
        out.append(abc[i])
        v = s(i,v)
    return "".join(out)

base = "bacbacbacbcb"
tests = tuple(map(elt, ("abcbacbc","bcbabcbcbc","abcbabcbcbc","bcbabcbacbc",base)))
@lru_cache(None)
def advance(state,i):
    return tuple(s(i,v) if v[i]<0 else v for v in state)

pinned = {}
def visit(v,state,w):
    if state[2]==E or state[3]==E: return
    if state[0]==state[1]==E and len(w)>=12:
        pinned[w] = state[4]==E
    if len(w)==L: return
    for i in range(3):
        if v[i]>0:
            u = s(i,v)
            if all(u[j]>0 for j in range(i)):
                visit(u,advance(state,i),w+abc[i])
visit(E,tests,"")
assert len([w for w in pinned if len(w)==24])==303

sources = ("bcbcbc","abcbcbc","bcbcb","cbcbc")
# Every reflection t with l(t v)<=24 has l(t)<=24+l(v).
# A reflection of length 2h+1 is conjugate to a simple by a word of length h.
# Enumerate positive root/coroot pairs by simultaneous simple conjugation.
unit = [(1,0,0),(0,1,0),(0,0,1)]
roots = dict(zip(unit,unit))
front = dict(roots)
def pairings(b):
    return tuple(sum(x*y for x,y in zip(row,b)) for row in A)
for _ in range((L+max(map(len,sources))-1)//2):
    nxt = {}
    for b,f in front.items():
        D = pairings(b)
        for i in range(3):
            nb = list(b)
            nb[i] -= D[i]
            if nb[i]<0: continue
            nb = tuple(nb)
            if nb in roots or nb in nxt: continue
            nf = list(f)
            nf[i] -= sum(f[j]*A[j][i] for j in range(3))
            nxt[nb] = tuple(nf)
    roots.update(nxt)
    front = nxt

def stars(word):
    v = elt(word)
    out = set()
    for b,f in roots.items():
        D = pairings(b)
        k = sum(x*y for x,y in zip(f,v))
        u = tuple(x-k*d for x,d in zip(v,D))
        rw = red(u)
        if len(rw)<=L:
            # Store inverse orbit coordinates for right descent tests.
            out.add(elt(rw[::-1]))
    return out
stars4 = [stars(w) for w in sources]

# Build right-descent closure, then compute subword membership simultaneously.
# For reduced wi, [u<=wi] equals [min(u,ui)<=w].
verts = list(set().union(*stars4,{E}))
idx = {v:i for i,v in enumerate(verts)}
step = [[],[],[]]
for v in verts:
    for i in range(3):
        u = s(i,v) if v[i]<0 else v
        if u not in idx:
            idx[u] = len(verts)
            verts.append(u)
        step[i].append(idx[u])
step = [np.asarray(row,dtype=np.int32) for row in step]
indices = [np.array([idx[u] for u in us],dtype=np.int32) for us in stars4]
initial = np.zeros(len(verts),dtype=bool)
initial[idx[E]] = True
print("roots, truncated star sizes (y,z,x1,x2), right closure:",
      len(roots),list(map(len,stars4)),len(verts),flush=True)

prev, stack = "", [initial]
stats, best, examples = Counter(), {}, []
best_w = {}
for w,ext in sorted(pinned.items()):
    m = 0
    while m<min(len(prev),len(w)) and w[m]==prev[m]: m+=1
    del stack[m+1:]
    for ch in w[m:]:
        stack.append(stack[-1][step[abc.index(ch)]])
    prev = w
    F = stack[-1]
    n = len(w)
    dy,dz = (int(F[ix].sum()) for ix in indices[:2])
    if elt(w)==elt(base):
        assert (n,dy,dz)==(12,20,17)
    assert min(dy,dz)>=n
    stats[n,"pinned"] += 1
    stats[n,"ext"] += ext
    key = n,ext
    if key not in best or (dy-n,-(dz-n)) < best[key]:
        best[key] = dy-n,-(dz-n)
        best_w[key] = w
    if ext:
        k = n-12
        Ny,Nz = dy-20,dz-17
        assert Ny>=0 and Nz>=0
        if Ny!=k-8: continue
        stats[n,"zero_ext"] += 1
        if Nz<k-4: continue
    elif dy==n:
        stats[n,"zero_nonext"] += 1
    if dy!=n or dz<=n: continue
    dx = tuple(int(F[ix].sum()) for ix in indices[2:])
    stats[n,"survive"] += 1
    stats[n,"zero_x"] += sum(d==n for d in dx)
    if len(examples)<15 or (n in dx and len(examples)<40):
        examples.append((w,ext,dy,dz,dx))

print("length pinned ext | min q_y (nonext,ext) | zero_y (nonext,ext) | survivors zero_x")
for n in range(12,L+1):
    print(n,stats[n,"pinned"],stats[n,"ext"],
          [best.get((n,b),(None,))[0] for b in (False,True)],
          [stats[n,k] for k in ("zero_nonext","zero_ext")],
          stats[n,"survive"],stats[n,"zero_x"])
print("survivor examples (top, extension, d_y, d_z, (d_x1,d_x2)):",examples)
for ext in (False,True):
    k = min((k for k in best if k[1]==ext and k[0]>=13),key=lambda k:(best[k],k[0]))
    print("closest (min q_y, then max q_z), extension =",ext,":",
          best_w[k], "length",k[0],"defects",(best[k][0],-best[k][1]))
```
