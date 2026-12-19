```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Scalar automaton: decide whether a branch EVER occurs at r=7 mod 9,
# not just whether it occurs at a bounded list of ranks. Carry along the
# site count mod 9; edge drift is ordinary selected length minus 2.
def compose(A,B):
    C = []
    for row in A:
        z = 0
        while row:
            bit = row & -row
            row ^= bit
            z |= B[bit.bit_length()-1]
        C.append(z)
    return C

def scalar_any(edges):
    # Three ordinary carries, six auxiliary states to split +/-2 edges.
    n = 81
    step = {j:[0]*n for j in (-1,0,1)}
    def edge(s,t,drift,sites):
        for i in range(9):
            step[drift][9*s+i] |= 1 << (9*t+(i+sites)%9)
    for s,opts in enumerate(edges):
        for t,l in opts:
            d = l-2
            if abs(d)<=1:
                edge(s,t,d,1)
            else:
                j = d//2
                aux = (3 if j<0 else 6)+t
                edge(s,aux,j,1)
                edge(aux,t,j,0)
    P,N = step[1],step[-1]
    B = [x|(1<<i) for i,x in enumerate(step[0])]
    while True:
        # Closure under B B, + B -, and - B + generates precisely
        # all drift-zero walks; prefixes need not have nonnegative drift.
        for k,rk in enumerate(B):
            mask = 1<<k
            for i,ri in enumerate(B):
                if ri&mask:
                    B[i] = ri|rk
        x = compose(P,compose(B,N))
        y = compose(N,compose(B,P))
        C = [a|b|c for a,b,c in zip(x,y,B)]
        if C==B:
            break
        B = C
    R = {0:B}
    for j,M in [(1,P),(-1,N)]:
        Q = compose(M,B)
        R[j] = compose(B,Q)
        R[2*j] = compose(R[j],Q)
    def yes(s,t,sites,d):
        return bool(R[d][9*s] & (1<<(9*t+sites%9)))
    return yes

T = list(product(range(3),repeat=2))
scalar = Counter()
fail = []
for rem in combinations_with_replacement(T,3):
    w = ((1,0),)+rem
    edges = [set() for _ in range(3)]
    for m in product(range(2),repeat=4):
        s = -sum(a*x for a,(x,y) in zip(m,w))%3
        t = sum(a*y for a,(x,y) in zip(m,w))%3
        edges[s].add((t,sum(m)))
    ever = scalar_any(edges)
    eye = [[int(s==t) for t in range(3)] for s in range(3)]
    def step(A):
        C = [[0]*3 for _ in range(3)]
        for s in range(3):
            for t,l in edges[s]:
                for z in range(3):
                    C[s][z] |= A[t][z]<<l
        return C
    D = [eye]
    for _ in range(7+9*8):
        D.append(step(D[-1]))
    pump = [(D[9][s][s]>>18)&1 for s in range(3)]
    F = [[[eye[s][t]*pump[s] for t in range(3)] for s in range(3)]]
    for j in range(1,len(D)):
        f = step(F[-1])
        F.append([D[j][s] if pump[s] else f[s] for s in range(3)])
    for c,d in T:
        eu = any(ever(s,s,7,1) for s in range(3))
        em = any(ever((t+d)%3,s,6,2-l) for s in range(3)
                 for t,l in edges[(s+c)%3])
        def at(A,r,i):
            if i==0:
                return any((A[r][s][s]>>(2*r+1))&1 for s in range(3))
            return any((A[r-1][(t+d)%3][s]>>(2*r-l))&1 for s in range(3)
                       for t,l in edges[(s+c)%3])
        labels = []
        for i,e in enumerate((eu,em)):
            if not e:
                assert not any(at(D,7+9*a,i) for a in range(9))
                labels.append("never")
                continue
            b = next((a for a in range(9) if at(F,7+9*a,i)),None)
            if b is None:
                labels.append("unresolved")
                fail.append((w,(c,d),i))
            else:
                gaps = [a for a in range(b) if not at(D,7+9*a,i)]
                labels.append("all" if not gaps else "all except a="+str(gaps))
        scalar[tuple(labels)] += 1
print("exact projected scalar branches (without,with):",dict(scalar),
      "unresolved examples:",fail[:8],flush=True)

# Signed block twists. The matrix A of positive columns is I+XT.
# Its cokernel on a cyclic word is the cokernel of I-(-T)^h.
# A nonzero kernel permits length 3 in one pair and length 2 elsewhere;
# a marked witness exists exactly if e1 is in the image.
periods = Counter()
words = Counter()
for x,y in product(range(9),repeat=2):
    B = -np.array([[x%3,y%3],[x//3,y//3]])
    P = np.eye(2,dtype=int)
    hword = []
    for h in range(1,78):
        P = P@B%3
        if h==5:
            start = P.copy()
        if h%9==5 and h<77:
            A = (np.eye(2,dtype=int)-P)%3
            im = {tuple(A@v%3) for v in product(range(3),repeat=2)}
            u,m = len(im)<9,(1,0) in im
            hword.append("B" if u and m else "U" if u else "M" if m else "-")
    assert np.array_equal(P,start) and "-" not in hword
    p = next(p for p in (1,2,4,8) if hword==hword[:p]*(8//p))
    periods[p]+=1
    words["".join(hword[:p])]+=1
print("signed twist exact branch period in a:",dict(periods),"words:",dict(words),flush=True)

# Unsigned block twists. An exact balanced 18-site loop anywhere in a
# witness proves all subsequent ranks of the same parity in a. Conversely
# absence even after reducing selected length mod 3 certifies absence if
# the whole residue transfer relation returns after 18 steps.
H = range(9)
U = (1,2,3,6)
def neg(v):
    return (-v)%3+3*((-(v//3))%3)
choices = [[] for _ in H]
for m in product(range(3),repeat=4):
    x = -sum(a*(u%3) for a,u in zip(m,U))%3
    y = -sum(a*(u//3) for a,u in zip(m,U))%3
    choices[x+3*y].append(m)
M = np.array(choices,dtype=np.int16)
L = M.sum(axis=2).astype(np.uint64)
tw = np.array([v for v in product(H,repeat=4)
               if v[1]!=neg(v[0]) or v[3]!=neg(v[2])],dtype=np.int16)
plus = [(s%3+1)%3+3*(s//3) for s in H]
profile = Counter()
unbad = 0
for off in range(0,len(tw),96):
    v = tw[off:off+96]
    out = (np.einsum('ijc,bc->bij',M,v%3)%3 +
           3*(np.einsum('ijc,bc->bij',M,v//3)%3))
    b = np.arange(len(v))[:,None]
    eye = np.broadcast_to(np.eye(9,dtype=np.uint64),(len(v),9,9))
    lo,hi,R = eye,np.zeros_like(eye),eye
    history = [eye]
    residues = {}
    for h in range(1,24):
        nlo,nhi,nr = (np.zeros_like(eye) for _ in range(3))
        for j in H:
            t = out[:,:,j]
            l = L[None,:,j,None]
            r = l%3
            z = R[b,t,:]
            nr |= ((z<<r)|(z>>(3-r))) & 7
            if h<=18:
                z = lo[b,t,:]
                nlo |= z<<l
                nhi |= (hi[b,t,:]<<l) | (z>>(64-l))
        R,lo,hi = nr,nlo,nhi
        if h<=14:
            history.append(lo)
        if h in (5,14,23):
            residues[h] = R
        if h==18:
            pump = ((hi[:,H,H]>>8)&1).astype(bool) # 72=64+8
    periodic = (residues[5]==residues[23]).all(axis=(1,2))
    F = np.where(pump[:,:,None],eye,np.uint64(0))
    labels = []
    for h in range(1,15):
        E = np.zeros_like(eye)
        for j in H:
            E |= F[b,out[:,:,j],:] << L[None,:,j,None]
        F = np.where(pump[:,:,None],history[h],E)
        if h in (5,14):
            un = (((F[:,H,H]>>(4*h+1))&1)!=0).any(axis=1)
            hit = (((F[:,plus,H]>>(4*h))&1)!=0).any(axis=1)
            upper = (((residues[h][:,plus,H]>>((4*h)%3))&1)!=0).any(axis=1)
            unbad += int((~un).sum())
            labels.append(np.where(hit,1,np.where(periodic & ~upper,0,2)))
    profile.update(zip(map(int,labels[0]),map(int,labels[1])))
print("unsigned twists marked branch (even a,odd a), 1=always 0=never 2=unresolved:",
      dict(profile),"unmarked uncertified parity classes:",unbad)
```
