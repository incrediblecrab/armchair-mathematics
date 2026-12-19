```python
from itertools import combinations
from collections import Counter
from time import monotonic

# Prime m: certify entire length profiles, without sampling slopes,
# intercepts or phases. At a fixed corner, divide differences by 3.
# An invertible affine map of F_m^2 sends its two disjoint strings to
# (j,0), 0<=j<a and (j,1), 0<=j<b: their starts differ transversely.
# For fixed q, the affine translation only translates the q-sumset.
def experiment(m):
    n = 3*m
    full = (1 << m)-1
    def rot(z,k):
        k %= m
        return ((z << k) & full) | (z >> (m-k))
    def local(a,b,q):
        rows = [0]*m
        for j in range(max(0,q-a),min(q,b)+1):
            i = q-j
            lo = (i*(i-1)+j*(j-1))//2
            width = 1+i*(a-i)+j*(b-j)
            rows[j%m] |= rot((1 << min(width,m))-1,lo)
        size = sum(z.bit_count() for z in rows)
        t = sum(bool(z) for z in rows)   # vertical projection
        if max(z.bit_count() for z in rows) < t:
            for d in range(m):           # all other projection directions
                z = 0
                for y,row in enumerate(rows):
                    z |= rot(row,d*y)
                t = min(t,z.bit_count())
        return size-1,t-1

    types = sorted(((a,b) for a in range(m+1) for b in range(a+1)),
                   key=lambda ab:(2*m-sum(ab),ab))
    D = [2*m-sum(ab) for ab in types]
    byD = {}
    vals,opts = [],[]
    for h,(a,b) in enumerate(types):
        byD.setdefault(D[h],[]).append(h)
        v = [local(a,b,q) for q in range(a+b+1)]
        vals.append(v)
        opts.append([sorted(((q,*v[q]) for q in range(r,a+b+1,3)),
                            key=lambda t:abs(2*t[0]-a-b)) for r in range(3)])

    def covers(h,R):
        # Modulo 3 the opposite corners must have equal counts, and
        # adjacent corners opposite counts. R specifies the residues.
        # If both tests pass, Kneser's bound precludes every possible
        # stabilizer of a proper sumset: trivial or a line in F_m^2.
        u,v,w,z = h
        right = vals[z]
        for i,A,a in opts[u][R[0]]:
            for j,B,b in opts[v][R[1]]:
                rem = n-i-j
                for k,C,c in opts[w][R[2]]:
                    l = rem-k
                    if 0 <= l < len(right) and l%3 == R[3]:
                        T,t = right[l]
                        if A+B+C+T >= m*m-1 and a+b+c+t >= m-1:
                            return True
        return False

    P = len(types)
    tally = Counter()
    unresolved = []
    for u in range(P):
        if 4*D[u] > 2*m+1: break
        for v in range(u,P):
            if D[u]+3*D[v] > 2*m+1: break
            for w in range(v,P):
                rest = 2*m+1-D[u]-D[v]-D[w]
                if D[w] > rest: break
                for z in byD.get(rest,()):
                    if z<w: continue
                    # Put the most populated corner last for count balancing.
                    h = (z,w,v,u)
                    packets = sum((a>0)+(b>0) for a,b in (types[t] for t in h))
                    tally[packets,"profiles"] += 1
                    if covers(h,(0,0,0,0)):
                        tally[packets,"all0"] += 1
                        continue
                    # Three possible diagonal pairings modulo symmetries
                    # of the square. Check both nonzero count residues.
                    failed = []
                    for diag in (1,2,3):
                        R = tuple(1 if j in (0,diag) else 2 for j in range(4))
                        if not (covers(h,R) or covers(h,tuple(3-r for r in R))):
                            failed.append(diag)
                    if failed:
                        tally[packets,"unresolved"] += 1
                        if len(unresolved)<4:
                            unresolved.append(([types[t] for t in h],failed))
                    else:
                        tally[packets,"other"] += 1
    print("m",m,"rows=(packets,profiles,all-counts-0-mod3 certificate,"
          "needs-other-residues,unresolved):",
          [(p,*(tally[p,k] for k in ("profiles","all0","other","unresolved")))
           for p in (6,7,8)],"first unresolved:",unresolved,flush=True)

start = monotonic()
for m in (3,5,7,11,13,17,19,23):
    experiment(m)
    if monotonic()-start > 85:
        break
```
