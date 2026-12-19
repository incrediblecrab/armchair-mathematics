```python
from functools import lru_cache
from math import gcd
from collections import Counter
from time import monotonic

# Independent tail verifier: return actual six-count witnesses, not
# feasibility bits. Try reducing the infinite tail to smaller base sizes.
D = (1, 2, 3)*2
F = (0, 1, 3, 4)

@lru_cache(maxsize=60000)
def profiles(m, L, f, e):
    n = 6*m
    ranges = [range(max(0, (l-1)//2)+1) for l in L]
    focal = [p for p in ranges[f] if 2*p*(L[f]-2*p) >= n]
    if not focal:
        return {}
    ranges[f] = range(focal[0], focal[-1]+1)
    out = {}
    for q in range(6):
        for P3 in range(ranges[2].start+ranges[5].start,
                        ranges[2].stop+ranges[5].stop-1):
            P2 = q*m-2*P3
            P = (3*m-P2-P3, P2, P3)
            lo = [max(ranges[i+3].start, P[i]-ranges[i].stop+1) for i in range(3)]
            hi = [min(ranges[i+3].stop-1, P[i]-ranges[i].start) for i in range(3)]
            if any(a>b for a,b in zip(lo,hi)):
                continue
            delta = lo[0]-hi[1]
            delta += (-e*q-delta)%3
            if delta > hi[0]-lo[1]:
                continue
            y = max(lo[1], lo[0]-delta)
            U = (y+delta, y, lo[2])
            p = tuple(v-x for v,x in zip(P,U))+U
            k = tuple(2*x for x in p)
            assert all(0<=v<=l and (not v or v<l) for v,l in zip(k,L))
            assert sum(k)==n and sum((d-1)*v for d,v in zip(D,k))==2*q*m
            assert k[f]*(L[f]-k[f])>=n
            B = sum(d*v for d,v in zip(D[3:],p[3:]))
            assert (B+e*q)%3==0
            out[q] = k
            break
    return out

def cover(P, base, step, f, deadline):
    phases = [(r,e) for r in range(base,base+step,2) for e in (-1,1)
              if gcd(1+e*r,6)==1]
    threshold = 2*P-5
    caps = (4*P//5,P//2,P//3)*2
    lower = [0]*6
    lower[f] = P//3
    stack = [(tuple(lower),caps)]
    leaves = Counter()
    nodes = 0
    while stack:
        A,Z = stack.pop()
        Z = tuple(min(z,Z[f]) for z in Z)
        if sum(Z)<threshold:
            continue
        A = [max(a,threshold-sum(Z)+z) for a,z in zip(A,Z)]
        A[f] = max(A)
        if any(a>z for a,z in zip(A,Z)):
            continue
        A = tuple(A)
        nodes += 1
        if nodes%64==0 and monotonic()>deadline:
            return False, ("time",nodes)
        def length(m):
            return tuple(6*m*a//P for a in A)
        S = profiles(step,length(step),f,0)
        chosen = []
        for r,e in phases:
            R = profiles(r,length(r),f,e)
            common = R.keys() & S.keys()
            if not common:
                break
            q = min(common)
            v,w = R[q],S[q]
            # For m=r+h*step use the counts v+h*w. Verify coefficients
            # after expanding the exact height identity and focal width.
            assert sum(v)==6*r and sum(w)==6*step
            assert sum(d*k for d,k in zip(D,v))==(6+2*q)*r
            assert sum(d*k for d,k in zip(D,w))==(6+2*q)*step
            Bv = sum(d*k for d,k in zip(D[3:],v[3:]))
            Bw = sum(d*k for d,k in zip(D[3:],w[3:]))
            assert (2*q+e*Bv)%6==0 and Bw%6==0
            c,z = length(r)[f]-v[f],length(step)[f]-w[f]
            assert v[f]*c>=6*r and w[f]*z>=6*step
            assert v[f]*z+w[f]*c>=0
            chosen.append(q)
        if len(chosen)==len(phases):
            leaves[tuple(chosen)] += 1
        elif sum(A)>=threshold or A==Z:
            return False, ("no common profile at lower corner",A,r,e)
        else:
            i = max(range(6),key=lambda j:Z[j]-A[j])
            mid = (A[i]+Z[i])//2
            stack.append((A,Z[:i]+(mid,)+Z[i+1:]))
            stack.append((A[:i]+(mid+1,)+A[i+1:],Z))
    return True,(nodes,sum(leaves.values()),dict(sorted(leaves.items())))

attempts = [(6,6,36),(6,6,180),(6,12,60),(6,12,180),(6,24,120),
            (8,6,36),(12,12,36),(12,12,72),(24,24,120)]
for base,step,P in attempts:
    completed = []
    deadline = monotonic()+24
    for f in F:
        ok, detail = cover(P,base,step,f,deadline)
        if not ok:
            print("base,step,P:",(base,step,P),"focus",f,detail,flush=True)
            break
        completed.append(detail)
    else:
        print("CERTIFIED all even m >=",base,"step",step,"grid",P,
              "base phases",[(r,e) for r in range(base,base+step,2)
                             for e in (-1,1) if gcd(1+e*r,6)==1],flush=True)
        for f,(nodes,leaves,patterns) in zip(F,completed):
            print("focus",f,"nodes",nodes,"leaves",leaves,
                  "first common q in each phase, frequencies:",patterns,flush=True)
        break
else:
    print("No compact cover finished; retain previous tail certificate.")
```
