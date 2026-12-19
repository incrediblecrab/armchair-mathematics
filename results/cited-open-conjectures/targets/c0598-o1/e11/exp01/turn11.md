```python
from itertools import combinations
from functools import reduce
from operator import or_
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def union(xs):
    return reduce(or_, xs, 0)

def run(m):
    # Outer graph: folded 5-cube on four bits. First give every outer
    # vertex two independent representatives. Then give EACH representative
    # its own induced C4. There are no edges between sister C4s.
    # This branches constructively on every missing rooted witness at once:
    # whenever a safe base reply exists, its four lifts form a common witness.
    outer = (1,2,4,8,15)
    n = 16*m
    I = np.arange(n)
    V = (1<<n)-1
    gen = [m*d+j for d in outer for j in range(m)]
    if m==8:
        gen += [1,2]   # C4 in binary (Gray-cycle) coordinates
    assert len(set(gen))==len(gen) and 0 not in gen
    A = [sum(1<<(i^d) for d in gen) for i in range(n)]
    N = [s|1<<i for i,s in enumerate(A)]
    D = tuple(m*i for i in (0,1,3,2))
    assert union(N[i] for i in D)==V
    assert all(union(N[i] for i in (0,a,b))!=V for a,b in combinations(range(1,n),2))
    if m==8:
        assert A[D[0]] & A[D[1]]

    # Direct induced path enumeration, fixing the first vertex to 0 by XOR
    # translation. Do not rely on substitution to infer the absence of P6.
    counts = [0]*6
    def path(v,d,av):
        counts[d-1] += n
        t = A[v]&av
        if d==5:
            counts[5] += n*t.bit_count()
        else:
            for j in bits(t):
                path(j,d+1,av&~N[v])
    path(0,1,V^1)
    assert counts[-1]==0
    print("order, edges, marked minimum dominating square, oriented P1..P6:",
          n,n*len(gen)//2,D,counts,flush=True)

    # Exact game with first cop at 0 by translation, other cops AND robber
    # in relative coordinates. Moving the first cop translates ALL axes.
    z = np.zeros(n,dtype=bool)
    z[[0]+gen] = True
    dif = I[:,None]^I[None,:]
    s2 = ~(z[None,:] | z[dif])
    s3 = s2[:,None,:] & ~z[dif][None,:,:]
    def step(x,safe,mobile,anchor):
        w = x.copy()
        for d in gen:
            w |= np.take(x,I^d,axis=-1,mode='clip')
        for ax in mobile:
            y = w.copy()
            for d in gen:
                y &= np.take(w,I^d,axis=ax,mode='clip')
            w = y
        if anchor:
            y = w.copy()
            for d in gen:
                y &= w[np.ix_(*([I^d]*w.ndim))]
            w = y
        return safe & w
    def stats(x):
        # Counts over ALL unordered cop multisets, with repetitions.
        t = x.sum(axis=-1,dtype=np.int64)
        def num(t):
            if t.ndim==1:
                return n*int(t[0])+n*int(t[1:].sum())//2
            eq = (I[:,None]==0) | (I[None,:]==0) | (I[:,None]==I[None,:])
            same = int(t[0,0])
            twice = int(t[eq].sum())-same
            distinct = int(t[~eq].sum())
            assert (n*twice)%3==(n*distinct)%6==0
            return n*same+n*twice//3+n*distinct//6
        return num(t),num(t!=0),int(t.min()),int(t.max())
    def fixed(s):
        x = s
        h = []
        while True:
            h.append(stats(x))
            y = step(x,s,range(x.ndim-1),True)
            if np.array_equal(x,y):
                return h
            x = y
    print("unrestricted 2-cop fixed point (states, nonempty multisets, min/max starts):",
          fixed(s2),flush=True)
    print("unrestricted 3-cop fixed point:",fixed(s3),flush=True)
    if m!=8:
        return

    # A safe robber in a guard's C4 is its antipode and isolated in the
    # guard residual. Every other safe robber lies on its own untouched C4.
    # Thus these are the exact joint rooted-hole fibers, not a relaxation.
    samebag = (dif//4)==0
    holes = s3 & (I[None,None,:]//4!=0) & ~samebag[:,None,:] & ~samebag[None,:,:]
    # Frozen pairs are distinguished from the mobile cop; the mobile cop
    # still has access to every vertex of the full graph.
    f = s3
    fh = []
    while True:
        fh.append(int(f.sum()))
        y = step(f,s3,(1,),False)
        if np.array_equal(y,f):
            break
        f = y
    joint = f & f.transpose(1,0,2)
    for a in range(n):
        joint[a] &= f[(I^a)[:,None],a,(I^a)[None,:]]
    assert not np.any(joint & ~holes)
    print("fixed guard pair (0,a), mobile b: total anchored states by round",fh,flush=True)
    for label,x in (("rooted cycles",holes),("exact evasion against each guard pair",joint)):
        y = step(x,s3,(0,1),True)
        omissions = []
        for i in range(4):
            a,b,c = D[:i]+D[i+1:]
            omissions.append([int(r)^a for r in np.flatnonzero(y[b^a,c^a])])
        print(label,"before/after one unrestricted move:",stats(x),stats(y),
              "viable starts for the four marked omissions:",omissions,flush=True)
        if label=="rooted cycles":
            print("initial cop multisets with NO start admitting a common rooted reply"
                  " to every move:",n*(n+1)*(n+2)//6-stats(y)[1],flush=True)

# Check the other structural exclusions on the outer quotient. No triple
# dominates there, so a dominating paw in a lift would project injectively
# to a triangle-containing four-set. An induced C6 cannot use two vertices
# of a proper module unless it is contained in the module (C6 is prime).
A0 = [sum(1<<(i^d) for d in (1,2,4,8,15)) for i in range(16)]
N0 = [s|1<<i for i,s in enumerate(A0)]
assert not any(A0[i]&A0[j] for i in range(16) for j in bits(A0[i]))
assert all(union(N0[i] for i in T)!=65535 for T in combinations(range(16),3))
rims = []
for T in combinations(range(16),6):
    t = sum(1<<j for j in T)
    if all((A0[j]&t).bit_count()==2 for j in T):
        # No triangles, so a 2-regular six-set must be a single C6.
        rims.append(T)
print("outer C6, dominating C6:",len(rims),
      sum(union(N0[i] for i in T)==65535 for T in rims),flush=True)
for m in (2,8):
    run(m)
```
