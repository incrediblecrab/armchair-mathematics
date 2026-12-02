```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb

# Independent calculation: count rank-selected flags, then apply Theorem 4.9.
# No incidence-inverse recurrence or polynomial products are used here.
@cache
def weights(r):
    L = (1 << (r-1)) - 1
    stable = [S for S in range(1 << (r-2)) if not S & (S << 1)]
    out = []
    for T in range(L+1):
        p = [0]*((r-1)//2+1)
        for S in stable:
            if not S & T:
                p[S.bit_count()] += (-1)**(r-1-S.bit_count()-T.bit_count())
        out.append(tuple(p))
    return out

@cache
def boolean_flags(k, R):
    if not R:
        return 1
    l = R.bit_length()
    return comb(k,l)*boolean_flags(l,R ^ (1 << (l-1)))

@cache
def capped_flags(s,j,R):
    # Number of R-flags internal to U(s,h) + B_j in the basis binom(h,a).
    if not R:
        return (1,) + (0,)*(s-1)
    l = R.bit_length()
    T = R ^ (1 << (l-1))
    p = [0]*s
    for a in range(max(0,l-j),min(s-1,l)+1):
        p[a] += comb(j,l-a)*boolean_flags(l,T)
    if l >= s:
        for a,v in enumerate(capped_flags(s,l-s,T)):
            p[a] += comb(j,l-s)*v
    return tuple(p)

@cache
def flat_weight(r,k):
    w = weights(r)
    if not k:
        return w[0]
    bit = 1 << (k-1)
    return tuple(sum(w[T+bit][e]*boolean_flags(k,T) for T in range(bit))
                 for e in range(len(w[0])))

@cache
def replacements(r,s,j):
    k = s+j
    bit = 1 << (k-1)
    A = [[0]*len(weights(r)[0]) for _ in range(r-j)]
    for T in range(bit):
        w = weights(r)[T+bit]
        for a,v in enumerate(capped_flags(s,j,T)):
            if v:
                for e,c in enumerate(w):
                    A[a][e] += v*c
    for a in range(s,r-j):
        A[a] = [-c for c in flat_weight(r,a+j)]
    return tuple(map(tuple,A))

@cache
def uniform(r,n):
    return tuple(sum(comb(n,k)*flat_weight(r,k)[e] for k in range(r))
                 for e in range((r-1)//2+1))

@cache
def part(r,s,j,h):
    A = replacements(r,s,j)
    return tuple(sum(comb(h,a)*p[e] for a,p in enumerate(A))
                 for e in range(len(A[0])))

def delta(r,s,h,m):
    return tuple(sum(comb(m,j)*part(r,s,j,h)[e] for j in range(r-s))
                 for e in range((r-1)//2+1))

def endpoint(r,s,u,v):
    h,m = s+1+u,r-s+v
    N = comb(h+m,r-1)
    W = sum(comb(h,a)*comb(m,r-1-a) for a in range(s,r))
    return tuple(W*c+N*z for c,z in zip(uniform(r,h+m),delta(r,s,h,m)))

def diff(row):
    while row:
        yield row[0]
        row = [tuple(b-a for a,b in zip(P,Q)) for P,Q in zip(row,row[1:])]

cuts = {
    6: ('-1/6',), 7: ('-1','-1/16'), 8: ('-1/3','-1/35'),
    9: ('-2','-1/6','-1/75'), 10: ('-2/3','-1/10','-1/150'),
    11: ('-3','-1/3','-1/18','-1/300'),
    12: ('-1','-1/5','-1/30','-1/650')
}

def signed_values(p,ts):
    d=len(p)-1
    vals=[p[0],p[-1]]
    for i,t in enumerate(ts):
        a,b=t.as_integer_ratio()
        vals.append((-1)**(d-i-1)*sum(c*a**e*b**(d-e) for e,c in enumerate(p)))
    return vals

for r in range(6,13):
    ts = tuple(map(Fraction,cuts[r]))
    D = 2*r-2
    checks = bases = nonzero = 0
    mins = [None]*(len(ts)+2)
    def check(p,base):
        global checks,bases,nonzero
        vals=signed_values(p,ts)
        assert min(vals)>=0, (r,p,vals)
        checks+=1
        nonzero+=any(p)
        if base:
            assert min(vals)>0
            bases+=1
            for i,z in enumerate(vals):
                mins[i] = z if mins[i] is None else min(mins[i],z)
    for i,p in enumerate(diff([uniform(r,r+a) for a in range(r+1)])):
        if i==r:
            assert not any(p)
        else:
            check(p,i==0)
    for s in range(1,r):
        rows=[list(diff([endpoint(r,s,u,v) for v in range(D+2-u)]))
              for u in range(D+2)]
        for j in range(D+2):
            for i,p in enumerate(diff([row[j] for row in rows if len(row)>j])):
                if i+j>D:
                    assert not any(p)
                else:
                    check(p,i+j==0)
    print("independent flag certificate",r,"vectors",checks,"nonzero",nonzero,
          "strict origins",bases,"origin minima [constant,leading,cuts]",mins,flush=True)

# Fully explicit overlapping mixed-cap test; compute ranks from the actual bases
# and enumerate the flats, without using the single-cap description.
r,n=6,11
blocks=[(3,(0,1,2,3)),(3,(4,5,6,7)),
        (5,(0,1,4,5,8,9,10)),(5,(2,3,6,7,8,9,10))]
caps=[(s,sum(1<<i for i in H)) for s,H in blocks]
E=(1<<n)-1
bases=[B for B in range(E+1) if B.bit_count()==r and
       all((B&H).bit_count()<=s for s,H in caps)]
rank=[max((A&B).bit_count() for B in bases) for A in range(E+1)]
flats=sorted((rank[A],A) for A in range(1,E)
             if all(rank[A|(1<<i)]>rank[A] for i in range(n) if not A>>i&1))
alpha=[0]*(1<<(r-1))
alpha[0]=1
chains={}
for k,F in flats:
    counts={0:1}
    for G,prev in chains.items():
        if G&F==G:
            for T,v in prev.items():
                counts[T]=counts.get(T,0)+v
    chains[F]={T|(1<<(k-1)):v for T,v in counts.items()}
    for T,v in chains[F].items():
        alpha[T]+=v
beta=alpha.copy()
for i in range(r-1):
    for T in range(len(beta)):
        if T>>i&1:
            beta[T]-=beta[T^(1<<i)]
g=[0]*3
for S in range(1<<(r-2)):
    if not S&(S<<1):
        g[S.bit_count()]+=beta[(len(beta)-1)^S]
aff=list(uniform(r,n))
for s,H in blocks:
    aff=[x+y for x,y in zip(aff,delta(r,s,len(H),n-len(H)))]
assert g==aff
A,B,C=g
print("explicit mixed example:",len(bases),"bases, proper nonempty flats by rank",
      [sum(k==j for k,F in flats) for j in range(1,r)],"maximal chains",alpha[-1],
      "gamma",g,"D",B*B-4*A*C,"36 G(-1/6)",36*A-6*B+C)
```
