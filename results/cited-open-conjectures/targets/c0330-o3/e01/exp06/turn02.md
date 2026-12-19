```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb

# Independent enumeration: choose core class weights first, then assign each
# rim bag a subset of those classes. Verify on expanded, loopless graphs.
sym = [tuple((a+e*i) % 5 for i in range(5))
       for a in range(5) for e in (-1,1)]
def perm(x,p):
    return tuple(x[i] for i in p)
def parts(n,k):
    for cuts in combinations(range(1,n), k-1):
        a = (0,)+cuts+(n,)
        yield tuple(y-x for x,y in zip(a,a[1:]))

def patterns(h,b,d,stab):
    for l in range(1,5):
        for w in combinations_with_replacement(range(1,max(h)+1),l):
            q = sum(w)-d
            if q <= 0 or l+(q<4)>4:
                continue
            sums = [sum(w[z] for z in range(l) if mask>>z&1)
                    for mask in range(1<<l)]
            rows = [[mask for mask,v in enumerate(sums) if v==x] for x in h]
            for O in product(*rows):
                # Exact maximum clique in common neighborhood of chord i,i+2:
                # either all-core, or one clique from the middle bag plus core.
                if any(min(sums[O[i]|O[(i+2)%5]],
                           sums[O[i]|O[(i+1)%5]|O[(i+2)%5]]-b[(i+1)%5])>d
                       for i in range(5)):
                    continue
                masks = tuple(sum(((O[i]>>z)&1)<<i for i in range(5))
                              for z in range(l))
                if 0 in masks or len(set(masks)) != l:
                    continue
                if any(w[z]==w[z+1] and masks[z]>masks[z+1] for z in range(l-1)):
                    continue
                cols = tuple(sorted(zip(masks,w)))
                if any(tuple(sorted((sum(((a>>p[i])&1)<<i for i in range(5)),v)
                                    for a,v in cols)) < cols for p in stab):
                    continue
                yield q,cols

def adj(r,c,cols,u):
    core = [mask for mask,v in cols for _ in range(v)] + [0]*u
    bags = [i for i in range(5) for _ in range(r[i])]
    R = len(bags)
    A = [0]*(R+len(core))
    defects = []
    for y in range(len(A)):
        for x in range(y):
            if x>=R:
                yes = True
            elif y>=R:
                yes = not (core[y-R]>>bags[x]&1)
                kind = 'spoke'
            else:
                i,j = bags[x],bags[y]
                yes = ((j-i)%5 in (1,4) or (i==j and c[i]))
                kind = 'internal' if i==j else 'chord'
            if yes:
                A[x] |= 1<<y
                A[y] |= 1<<x
            else:
                defects.append((x,y,kind))
    return A,defects

def has_target(A,s):
    # Enumerate actual s-cliques and look for the middle edge of a P4 in
    # their common neighborhood. Its outer neighbors must be distinct.
    def path(C):
        B = C
        while B:
            b = B & -B
            B ^= b
            nb = A[b.bit_length()-1] & C
            mids = nb & B
            while mids:
                c = mids & -mids
                mids ^= c
                left = nb ^ c
                right = (A[c.bit_length()-1] & C) ^ b
                if left and right and (left|right).bit_count() >= 2:
                    return True
        return False
    def clique(P,C,t):
        if not t:
            return path(C)
        while P.bit_count() >= t and C.bit_count() >= t+4:
            z = P & -P
            P ^= z
            nz = A[z.bit_length()-1]
            if clique(P & nz,C & nz,t-1):
                return True
        return False
    V = (1<<len(A))-1
    return clique(V,V,s)

for d in range(4):
    counted, classes, qhist, progress = Counter(), Counter(), Counter(), Counter()
    best = None
    for R in range(5,13+d-d*(d-1)):
        m = R+d
        if not m%2:
            continue
        for r in parts(R,5):
            for c in product(*[(0,1) if t>1 else (0,) for t in r]):
                shape = tuple(zip(r,c))
                if any(perm(shape,p)<shape for p in sym):
                    continue
                stab0 = [p for p in sym if perm(shape,p)==shape]
                b = tuple(r[i] if c[i] else 1 for i in range(5))
                cap = tuple(d+min(b[i-1],b[(i+1)%5]) for i in range(5))
                H = sum(r[i-1]*r[i]+c[i]*comb(r[i],2) for i in range(5))
                cutoff = H+d*R+comb(d,2)-(m+3)//2
                if sum(x*y for x,y in zip(r,cap))<=cutoff:
                    continue
                for h in product(*(range(v+1) for v in cap)):
                    D = sum(x*y for x,y in zip(r,h))
                    if D<=cutoff or any(perm(h,p)<h for p in stab0):
                        continue
                    stab = [p for p in stab0 if perm(h,p)==h]
                    for q,cols in patterns(h,b,d,stab):
                        s = max(q,4)
                        u = s-q
                        A,defects = adj(r,c,cols,u)
                        E = sum(v.bit_count() for v in A)//2
                        rhs = comb(s,2)+s*m+(m+3)//2
                        assert E==comb(s+d,2)+(s+d)*R-D+H and E<rhs
                        classes[len(cols)+bool(u)] += 1
                        qhist[q] += 1
                        counted['patterns'] += 1
                        if has_target(A,s):
                            counted['already contains target'] += 1
                            continue
                        bad = Counter()
                        totals = Counter(k for x,y,k in defects)
                        first = None
                        for x,y,k in defects:
                            A[x] |= 1<<y
                            A[y] |= 1<<x
                            if not has_target(A,s):
                                bad[k] += 1
                                if first is None:
                                    first = (x,y,k)
                            A[x] ^= 1<<y
                            A[y] ^= 1<<x
                        progress[tuple(int(not bad[k]) for k in
                                       ('spoke','chord','internal'))] += 1
                        missed = sum(bad.values())
                        data = dict(s=s,d=d,r=r,clique_bags=c,cols=cols,
                                    universals=u,edges=E,rhs=rhs,
                                    misses=dict(bad),total=dict(totals),
                                    first_failed_insertion=first)
                        if not missed:
                            print("COUNTEREXAMPLE",data,flush=True)
                            raise SystemExit
                        if best is None or missed<best[0]:
                            best = (missed,data)
    print("d",d,dict(counted),"class counts",dict(classes),
          "q counts",dict(qhist),"defect outcomes",dict(progress),
          "fewest failing individual insertions",best,flush=True)
```
