```python
from itertools import product

# Three rotation orbits C,B,A. C is a marked cycle. Seek a genuinely bad
# outside vertex B_0 which becomes good after deleting C, not a vertex that
# was already good. Require strict Hall slack around every C vertex.
def search(k):
    m = (1 << k) - 1
    def bits(x):
        while x:
            b = x & -x
            yield b.bit_length()-1
            x ^= b
    def neg(x):
        return sum(1 << (-i % k) for i in bits(x))
    def rot(x,i):
        return (x << i | x >> (k-i)) & m
    inside = [x for x in range(0,m+1,2) if not x & neg(x)]
    pairs = [(x,y) for x in range(m+1) for y in range(m+1) if not x & neg(y)]
    def orbit(x,y,z):
        return tuple(rot(x,i) | rot(y,i)<<k | rot(z,i)<<(2*k) for i in range(k))
    def cl(rows,U):
        a = U
        for j in bits(U):
            a |= rows[j]
        return a
    def slack(rows,F):
        U = (F-1) & F
        ans = 999
        while U:
            ans = min(ans, cl(rows,U).bit_count()-2*U.bit_count())
            if ans < 0:
                break
            U = (U-1) & F
        return ans
    def marked(rows,F,S):
        if F.bit_count() != S.bit_count()+1:
            return 0
        return sum(1<<j for j in bits(F) if S & ~cl(rows,F^(1<<j)) == 0)
    def girth(rows):
        best = len(rows)+1
        for i in range(len(rows)):
            layer, seen, t = rows[i], 0, 1
            while layer and t < best:
                if layer >> i & 1:
                    best = t
                    break
                seen |= layer
                layer = cl(rows,layer) & ~seen
                t += 1
        return best
    cnt = [0]*5
    example = None
    # C_0's sole C target is C_1. Fix B_0 -> C_0,C_1; enumerate
    # ALL other cross arcs subject to asymmetry, with no B-C mark prescribed.
    for cb,bc in pairs:
        if bc & 3 != 3:
            continue
        for ca,ac in pairs:
            C = orbit(2,cb,ca)
            if not (cb or ca):
                continue
            for bb,aa in product(inside,repeat=2):
                for ba,ab in pairs:
                    B,A = orbit(bc,bb,ba),orbit(ac,ab,aa)
                    rows = C+B+A
                    F,G,H = C[0],B[0],A[0]
                    S,T,J = (cl(rows,f) & ~f for f in (F,G,H))
                    if F.bit_count()-S.bit_count()!=1 or G.bit_count()-T.bit_count() not in (1,2):
                        continue
                    if H.bit_count()>J.bit_count():
                        continue
                    cnt[0] += 1
                    # Exact neighborhoods in the induced graph on B and A.
                    Gs = G & ~m
                    if (cl(rows,Gs) & ~m).bit_count() < 2*Gs.bit_count():
                        continue
                    cnt[1] += 1
                    mc,mb = marked(rows,F,S),marked(rows,G,T)
                    if not mc & 2:
                        continue
                    marks = orbit(mc&m,mc>>k&m,mc>>(2*k)) + orbit(mb&m,mb>>k&m,mb>>(2*k)) + (0,)*k
                    incoming = 0
                    for a in marks:
                        incoming |= a
                    if incoming != (1<<(3*k))-1 or girth(marks)!=k:
                        continue
                    cnt[2] += 1
                    sc,sb = slack(rows,F),slack(rows,G)
                    if sc<1 or sb<0:
                        continue
                    cnt[3] += 1
                    if any(i!=j and x & y == x for i,x in enumerate(rows) for j,y in enumerate(rows)):
                        continue
                    if any(closed != (1<<(3*k))-1 for closed in
                           (reachable(rows,i) for i in (0,k,2*k))):
                        continue
                    cnt[4] += 1
                    item = (min(sc,sb),tuple(tuple(bits(x)) for x in (F,G,H,mc,mb)),(sc,sb))
                    if example is None or item>example:
                        example=item
    print(k, "stage counts:",cnt, "best (quality, F_C,F_B,F_A,marks_C,marks_B, slacks):",example,flush=True)

def reachable(rows,i):
    a=1<<i
    while True:
        t=a
        for j in range(len(rows)):
            if a>>j&1:
                t|=rows[j]
        if t==a:
            return a
        a=t

for k in (3,4):
    search(k)
```
