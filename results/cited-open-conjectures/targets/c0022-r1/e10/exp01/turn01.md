```python
from math import comb, isqrt
from collections import Counter
from time import monotonic

# f(T) = T^3 - a*T^2 + b*T - c. For each (a,b) mod p,
# record exactly which residues c allow a root.
def residue_table(p):
    table = []
    for a in range(p):
        for b in range(p):
            mask = 0
            for t in range(p):
                mask |= 1 << ((t*((t-a)*t+b)) % p)
            table.append(mask)
    return p, table

sieve = [residue_table(p) for p in (17,19,23,29,31,37,41,43,47,53,59,61)]

def integer_root(a,b,c,k,v):
    # f(0)<0, f(k)>0, f(v)<0, f(a)>0; v=w4+w5.
    # Each bracket therefore contains exactly one real root.
    for lo,hi,direction in ((0,k,1),(k,v,-1),(v,a,1)):
        lo += 1
        hi -= 1
        while lo <= hi:
            t = (lo+hi)//2
            y = ((t-a)*t+b)*t-c
            if y == 0:
                return t
            if direction*y < 0:
                lo = t+1
            else:
                hi = t-1
    return None

def sign(x):
    return (x>0)-(x<0)

def radical_sign(x,y,q):
    # sign(x+y*sqrt(q)), all arguments integral
    if not q or not y: return sign(x)
    if not x or sign(x)==sign(y): return sign(y)
    return sign(x)*sign(x*x-y*y*q)

def score_signs(k,a,c,r):
    s,p = a-r,c//r
    q = s*s-4*p
    if 2*r >= s and (2*r-s)**2 >= q:
        s,p,q = 2*r,r*r,0
    # T=theta_1^2=(s+sqrt(q))/2, T^2=s*T-p.
    # D(10,11)>0 iff 10000*(k-1)^2*T > (121*T+k*(21*k-142))^2.
    e = k*(21*k-142)
    l = 10000*(k-1)**2-242*e-14641*s
    m = 14641*p-e*e
    return (radical_sign(l*s+2*m,l,q),
            radical_sign(k*(7*k+11)-9*s,-9,q)), (s,q)

def anti_mult(k,c2,N,a,b,c,r):
    # N=|X|/4; multiplicities below are for the positive square roots.
    # The first three normalized antisymmetric even moments are 1,k,mu.
    mu = k*k+k*(k-1)*c2
    def multiplicity(t):
        num = N*(mu-(a-t)*k+c//t)
        den = 3*t*t-2*a*t+b
        return divmod(num,den)
    mr,rem = multiplicity(r)
    if rem or mr <= 0: return False
    s = a-r
    q = s*s-4*(c//r)
    z = isqrt(q)
    if z*z == q:
        ms = [multiplicity(t) for t in ((s-z)//2,(s+z)//2)]
        return all(not rem and m>0 for m,rem in ms) and mr+sum(m for m,_ in ms)==N
    m,rem = divmod(N-mr,2)
    return not rem and m>0 and r*mr+s*m==k*N

def bad_intersection(k,cs):
    c = [0,1,*cs,k//2,*(k-x for x in reversed(cs)),k-1,k]
    b = [k-x for x in c]
    # Quick tests from v_2(L), before constructing the higher matrices.
    for h in range(13):
        tests = [(h, (c[h]*b[h-1] if h else 0)
                     +(b[h]*c[h+1] if h<12 else 0)-k)]
        if h>=2: tests.append((h-2,c[h]*c[h-1]))
        if h<=10: tests.append((h+2,b[h]*b[h+1]))
        for j,num in tests:
            if num<0 or num%c[2]: return (h,2,j,num,c[2])
    prev = [[int(h==j) for j in range(13)] for h in range(13)]
    cur = [[c[h] if j==h-1 else b[h] if j==h+1 else 0
            for j in range(13)] for h in range(13)]
    for i in range(1,12):
        nxt = [[0]*13 for _ in range(13)]
        for h in range(13):
            for j in range((h+i+1)%2,13,2):
                num = ((c[h]*cur[h-1][j] if h else 0)
                       +(b[h]*cur[h+1][j] if h<12 else 0)
                       -b[i-1]*prev[h][j])
                val,rem = divmod(num,c[i+1])
                if rem or val<0: return (h,i+1,j,num,c[i+1])
                nxt[h][j] = val
        prev,cur = cur,nxt
    return None

def run(k):
    h = k//2
    counts = Counter(raw=comb(h+3,4))
    signs, outcomes = Counter(), Counter()
    examples = {}
    feasible = []
    for c2 in range(1,h+1):
        n2,rem = divmod(k*(k-1),c2)
        if rem: continue
        w2 = (k-1)*c2
        for c3 in range(c2,h+1):
            n3,rem = divmod(n2*(k-c2),c3)
            if rem: continue
            w3 = (k-c2)*c3
            for c4 in range(c3,h+1):
                n4,rem = divmod(n3*(k-c3),c4)
                if rem: continue
                w4 = (k-c3)*c4
                for c5 in range(c4,h+1):
                    n5,rem = divmod(n4*(k-c4),c5)
                    if rem or n5*(k-c5)%h: continue
                    counts["integral_layers"] += 1
                    w5 = (k-c4)*c5
                    v = w4+w5
                    a = k+w2+w3+v
                    b = k*(w3+v)+w2*v+w3*w5
                    c = k*w3*w5
                    for prime,tab in sieve:
                        if not ((tab[(a%prime)*prime+b%prime] >> (c%prime)) & 1):
                            break
                    else:
                        counts["pass_modular"] += 1
                        r = integer_root(a,b,c,k,v)
                        if r is None: continue
                        counts["integer_root"] += 1
                        pair,T = score_signs(k,a,c,r)
                        signs[pair] += 1
                        if pair != (1,1): continue
                        cs = (c2,c3,c4,c5)
                        m_ok = anti_mult(k,c2,k+n3+n5,a,b,c,r)
                        bad = bad_intersection(k,cs)
                        kind = (m_ok,bad is None)
                        outcomes[kind] += 1
                        examples.setdefault(kind,(k,cs,(a,b,c),r,T,bad))
                        if kind==(True,True): feasible.append((k,cs))
    return counts,signs,outcomes,examples,feasible

tot,sg,oc = Counter(),Counter(),Counter()
ex,targets = {},[]
start = monotonic()
for k in range(34,297,2):
    ct,ss,oo,ee,ff = run(k)
    tot.update(ct); sg.update(ss); oc.update(oo); targets.extend(ff)
    for key,val in ee.items(): ex.setdefault(key,val)
    if k in (64,96,128,160,192,224,256,280,296):
        print("through",k,"counts",dict(tot),"double wins",sg[1,1],
              "outcomes (anti multiplicities OK, intersections OK)",dict(oc),
              "seconds",round(monotonic()-start,1),flush=True)
print("exact sign pairs",sorted(sg.items()))
print("first example by outcome (k, c2..c5, (a,b,c), integer root, (s,q), first bad p)",ex)
print("targets passing both necessity checks",len(targets),targets[:100])
```
