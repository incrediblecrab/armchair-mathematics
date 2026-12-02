```python
import numpy as np
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.fields import field

def profile(a):
    return tuple(x for i, u in enumerate(a)
                 for x in (u, u**0, -1-a[(i+1) % 3]))

def trace(e, z, one, zero):
    A, B, C, D = one, zero, zero, one
    for w in e:
        A, B, C, D = z*A+w*C, z*B+w*D, A, B
    return A+D

R, a, b, c, z = ring("a,b,c,z", sp.ZZ)
abc = (a,b,c)
E = tuple(-u*(1+abc[(i+1) % 3]) for i,u in enumerate(abc))
P = trace(profile(abc), z, R.one, R.zero)
print("nine-weight trace:", P)
print("nine-weight minus coarse trace:", P-trace(E, z**3, R.one, R.zero))

def increments(e, one):
    w = [one]
    for v in e[:-1]:
        w.append(one/(v*w[-1]))
    c = -e[-1]*w[-1]*w[0]
    return tuple(w + [-v/c if i % 2 == 0 else -c*v for i,v in enumerate(w)])

def replay(alpha, zero):
    k = 14
    l, r = [zero]*(k+1), [zero]*(k+1)
    vertices = [(0,tuple(l)), (1,tuple(r))]
    for j,d in enumerate(alpha):
        if j % 2 == 0:
            l = [l[0]+d] + [zero]*k
            for i in range(2,k+1):
                rhs = r[0]*l[i-2] if i%4 in (2,3) else l[0]*r[i-2]
                l[i] = rhs-r[i]
                if i == 2:
                    l[1] = l[2]
            vertices.append((0,tuple(l)))
        else:
            r = [r[0]+d] + [zero]*k
            for i in range(2,k+1):
                rhs = r[0]*l[i-2] if i%4 in (2,3) else l[0]*r[i-2]
                r[i] = rhs-l[i]
            vertices.append((1,tuple(r)))
    cycle = vertices[:-2]
    residuals = 0
    for j in range(len(cycle)):
        (_,L), (_,U) = sorted((cycle[j-1],cycle[j]), key=lambda v:v[0])
        assert L[1] == L[2] and U[1] == zero
        for i in range(2,k+1):
            rhs = U[0]*L[i-2] if i%4 in (2,3) else L[0]*U[i-2]
            residuals += int(L[i]+U[i] != rhs)
    return (vertices[-2:] == vertices[:2], len(set(cycle)),
            sum(cycle[j] == cycle[j-2] for j in range(len(cycle))), residuals)

K,t = field("t", sp.QQ)
s = -t*(t+2)/(1+2*t)
e = profile((t,t,s))
alpha = increments(e,K.one)
print("specialized sum E:", -t*(1+t)-t*(1+s)-s*(1+t))
print("symbolic increments:", tuple(str(sp.factor(v.as_expr())) for v in alpha))
print("replay (zero-edge return, distinct vertices, cyclic backtracks, nonzero residuals / 234):",
      replay(alpha,K.zero))

# Independently enumerate the four cycle-matching sums modulo 5.
tails = (np.indices((4,)*8,dtype=np.int16).reshape(8,-1).T + 1)
profiles = np.column_stack((np.ones(len(tails),dtype=np.int16),tails))
S = np.zeros((len(profiles),4),dtype=np.int32)
for mask in range(1,1<<9):
    if mask & (((mask<<1)&511) | (mask>>8)):
        continue
    idx = [i for i in range(9) if (mask>>i)&1]
    S[:,len(idx)-1] += profiles[:,idx].prod(axis=1,dtype=np.int32)
passes = np.logical_and.accumulate(S%5 == 0,axis=1)
print("F5 profiles tested:",len(profiles),"successive survivor counts:",passes.sum(axis=0).tolist())
F = sp.GF(5)
hits = profiles[passes[:,-1]]
replays = {}
for i,row in enumerate(hits):
    e5 = tuple(F.convert(int(x)) for x in row)
    alpha5 = increments(e5,F.one)
    result = replay(alpha5,F.zero)
    replays[result] = replays.get(result,0)+1
    if i == 0:
        print("first F5 weights:", tuple(map(int,e5)))
        print("first F5 increments:", tuple(map(int,alpha5)))
print("F5 replay histogram:", replays)
```
