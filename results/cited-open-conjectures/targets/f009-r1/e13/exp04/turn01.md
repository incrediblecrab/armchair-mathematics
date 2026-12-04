```python
from itertools import combinations, product, islice
from collections import Counter
import numpy as np

I = np.int64
def orbit(w):
    a,b = w
    return ((a,b),(-b,a-b),(b-a,-a))

def generators(n,H,q,mixed):
    A = [(z,*u) for z in (0,H) for u in orbit((2*n,0))]
    A += [(q,*u) for u in orbit((n+1,n))]
    V = {(z,a,b,0,0) for z,a,b in A} | {(z,0,0,a,b) for z,a,b in A}
    if mixed is not None:
        j,w = mixed
        V.update((j,*u,*v) for u in orbit(w) for v in orbit(w))
    return np.array(sorted(V),dtype=I)

# Exhaust all supporting hyperplanes through five affinely independent
# generators. Compute every 4-by-4 minor by integer Laplace expansion.
def facets(V):
    out = set()
    it = combinations(range(len(V)),5)
    while batch := list(islice(it,4096)):
        T = V[np.array(batch)]
        D = T[:,1:] - T[:,:1]
        top,bot = {},{}
        for a,b in combinations(range(5),2):
            top[a,b] = D[:,0,a]*D[:,1,b]-D[:,0,b]*D[:,1,a]
            bot[a,b] = D[:,2,a]*D[:,3,b]-D[:,2,b]*D[:,3,a]
        C = []
        for j in range(5):
            cols = [k for k in range(5) if k!=j]
            c = np.zeros(len(T),dtype=I)
            for x,y in combinations(range(4),2):
                k,l = [p for p in range(4) if p not in (x,y)]
                c += (-1)**(j+x+y-1)*top[cols[x],cols[y]]*bot[cols[k],cols[l]]
            C.append(c)
        N = np.stack(C,axis=1)
        b = (N*T[:,0]).sum(axis=1)
        dif = N@V.T-b[:,None]
        lo,hi = dif.min(axis=1),dif.max(axis=1)
        keep = (lo!=hi)&((lo==0)|(hi==0))
        F = np.column_stack((N,b))[keep]
        F *= np.where(hi[keep]==0,1,-1)[:,None]
        if len(F):
            F //= np.gcd.reduce(np.abs(F),axis=1)[:,None]
            out.update(map(tuple,F))
    return np.array(sorted(out),dtype=I)

def planar_reps(V,m):
    L,U = m*V[:,1:3].min(axis=0),m*V[:,1:3].max(axis=0)
    W = [w for w in product(range(L[0],U[0]+1),range(L[1],U[1]+1))
         if w==min(orbit(w)) and
         all(L[0]<=a<=U[0] and L[1]<=b<=U[1] for a,b in orbit(w))]
    return np.array(W,dtype=I)

def counts(V,F,m,diag_only=False):
    W = planar_reps(V,m)
    zero = np.all(W==0,axis=1)
    wt = np.where(zero,1,3)
    if diag_only:
        i = j = np.arange(len(W))
    else:
        i,j = np.triu_indices(len(W))
    lo = np.full(len(i),m*V[:,0].min(),dtype=I)
    hi = np.full(len(i),m*V[:,0].max(),dtype=I)
    ok = np.ones(len(i),dtype=bool)
    for a,b,c,d,e,h in F:
        r = m*h-(b*W[:,0]+c*W[:,1])[i]-(d*W[:,0]+e*W[:,1])[j]
        if a>0: hi = np.minimum(hi,r//a)
        elif a<0: lo = np.maximum(lo,-(r//(-a)))
        else: ok &= r>=0
    k = np.maximum(hi-lo+1,0)*ok
    S = int((k*(i==j)*wt[i]).sum())
    if diag_only: return S
    E = (k*wt[i]*wt[j]*np.where(i==j,1,2)).sum()
    X = (k*wt[i]*wt[j]*(zero[i]|zero[j])).sum()
    B = (k*(zero[i]&zero[j])).sum()
    assert B==m*(V[:,0].max()-V[:,0].min())+1
    return tuple(map(int,(E,X,B,S,B)))

def pmul(*factors):
    out = [1]
    for f in factors: out = np.convolve(out,f)
    return out
a,s,h = [1,-1],[1,1,1],[1,0,-1]
den = [pmul(*[a]*6),pmul(*[a]*4,s),pmul(a,a,s,s),
       pmul(a,a,h,h),pmul(a,a,[1,0,1,0,1])]

def mult(T):
    E,X,B,S,U = map(int,T)
    # First two: proposed split; next two: trivial-rotation split;
    # last two: induced from (0,1) and (1,2), up to conjugation.
    nums = [E-2*X+B+v*3*(S-U) for v in (1,-1)]
    nums += [E+4*X+4*B+v*(3*S+6*U) for v in (1,-1)]
    nums += [2*(E+X-2*B),2*(E-2*X+B)]
    assert all(x%18==0 for x in nums),(T,nums)
    return tuple(x//18 for x in nums)

G = list(product(range(3),range(3),range(2)))
def act(P,g):
    r,t,k = g
    x,y = P[:,1:3],P[:,3:]
    if k: x,y = y,x
    def rot(A,r):
        a,b = A.T
        return (a,b) if r==0 else ((-b,a-b) if r==1 else (b-a,-a))
    return np.column_stack((P[:,0],*rot(x,r),*rot(y,t)))

def rank(rows):
    A = [[int(v) for v in row] for row in rows]
    k = 0
    for j in range(5):
        p = next((p for p in range(k,len(A)) if A[p][j]),None)
        if p is None: continue
        A[k],A[p] = A[p],A[k]
        for p in range(k+1,len(A)):
            if A[p][j]:
                a,b = A[k][j],A[p][j]
                A[p] = [a*v-b*w for v,w in zip(A[p],A[k])]
        k += 1
    return k

def audit(V,F,N1):
    lookup = {tuple(v):i for i,v in enumerate(V)}
    perms = [[1<<lookup[tuple(v)] for v in act(V,g)] for g in G]
    touch = V@F[:,:5].T==F[:,5]
    masks = [sum(1<<int(i) for i in np.flatnonzero(col)) for col in touch.T]
    full = (1<<len(V))-1
    faces,todo = {full},[full]
    while todo:
        f = todo.pop()
        for h in masks:
            u = f&h
            if u.bit_count()>=3 and u not in faces:
                faces.add(u)
                todo.append(u)
    box = [range(int(l),int(h)+1) for l,h in zip(V.min(axis=0),V.max(axis=0))]
    L = np.array(list(product(*box)),dtype=I)
    for f in F:
        L = L[L@f[:5]<=f[5]]
    assert len(L)==N1
    tight = L@F[:,:5].T==F[:,5]
    fix = np.array([np.all(act(L,g)==L,axis=1) for g in G])
    good,bad = Counter(),Counter()
    first_bad = None
    while faces:
        f = min(faces)
        ix = [i for i in range(len(V)) if (f>>i)&1]
        imgs = [sum(p[i] for i in ix) for p in perms]
        faces.difference_update(imgs)
        dim = rank(V[ix[1:]]-V[ix[0]])
        if dim<=1: continue
        stab = [g for g,img in enumerate(imgs) if img==f]
        active = [k for k,h in enumerate(masks) if f&h==f]
        witness = fix[stab].all(axis=0)&tight[:,active].all(axis=1)
        if witness.any(): good[dim] += 1
        else:
            bad[dim] += 1
            if first_bad is None:
                first_bad = (dim,V[ix].tolist(),[G[g] for g in stab])
    return tuple(good[d] for d in range(2,6)),tuple(bad[d] for d in range(2,6)),first_bad

short = sorted({min(orbit((a,b))) for a,b in product(range(-2,3),repeat=2)
                if 0<max(abs(a),abs(b),abs(a-b))<=2})
cases = [(1,2,1,None)]
cases += [(1,2,1,(j,w)) for w in short for j in (0,1)]
cases += [(n,H,q,None) for n,H,q in [(1,3,1),(1,4,1),(1,4,2),(2,2,1),(2,3,1)]]
seen = {}
for n,H,q,mixed in cases:
    tag = (n,H,q,mixed)
    V = generators(*tag)
    F = facets(V)
    key = F.tobytes()
    if key in seen:
        print("same hull:",tag,"=",seen[key],flush=True)
        continue
    seen[key] = tag
    N = np.array([counts(V,F,m) for m in range(6)],dtype=I)
    T = np.column_stack([np.convolve(N[:,k],den[k])[:6] for k in range(5)])
    M = [mult(row) for row in T]
    # The swap fixed polytope has dimension 3 and denominator dividing 2.
    # Its series times (1-t^2)^4 has degree <=7, so the two coefficients
    # below detect any tail of phi after degree 5, with denominator (1+t)^2.
    NS = list(N[:,3])+[counts(V,F,m,True) for m in (6,7)]
    tail = np.convolve(NS,den[3])[6:8].tolist()
    good,bad,obstruction = audit(V,F,int(N[1,0]))
    print("case",tag,"facets",len(F),"face orbits pass/fail (dim 2..5)",good,bad,
          "split (deg 2..4)",[row[:2] for row in M[2:5]],
          "min over all irreps (deg 2..4)",[min(row) for row in M[2:5]],
          "swap tail",tail,flush=True)
    if tag==cases[0] or min(map(min,M))<0 or any(tail):
        print("  N_0..5 =",N.tolist(),"\n  phi_0..5 =",T.tolist(),
              "\n  mult_0..5 =",M,"\n  swap N_6,7 =",NS[-2:],
              "\n  first bad face and whole stabilizer =",obstruction,flush=True)
print("distinct hulls:",len(seen))
```
