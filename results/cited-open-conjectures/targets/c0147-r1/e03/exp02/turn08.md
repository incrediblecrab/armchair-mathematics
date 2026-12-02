```python
from collections import Counter
from itertools import accumulate, combinations

# All-r test at k=4 for the same rectangle. Write [j]=(1-q^j)/(1-q).
# For r>=3, C=q^r F_r U_r, F_r=[r]!^2 prod_{j=4}^r [r+4+j].
# Compute the generating function of U_r, then try to certify its sign
# after smoothing by a FIXED product S of q-integers dividing F_r.
def clean(p):
    return {key:v for key,v in p.items() if v}

def factor(p,h):
    b = Counter(p)
    for (t,j),v in p.items():
        b[t+1,j+h] -= v
    return clean(b)

def divide_z(p,h):
    q = {}
    row = {}
    last = max(t for t,j in p)
    for t in range(last+1):
        a = Counter({j:v for (s,j),v in p.items() if s==t})
        for j,v in row.items():
            a[j+h] += v
        row = clean(a)
        if t < last:
            q.update({(t,j):v for j,v in row.items()})
    return None if row else q

def divide_q(p,h):
    out = {}
    for t in range(max(t for t,j in p)+1):
        row = {j:v for (s,j),v in p.items() if s==t}
        if not row:
            continue
        a = []
        for j in range(max(row)+1):
            a.append(row.get(j,0)+(a[j-h] if j>=h else 0))
        assert not any(a[-h:])
        out.update({(t,j):v for j,v in enumerate(a) if v})
    return out

def rational():
    # Q=(1,q,q^2,q^3). Complement in (r^4), then use the Schur
    # creation identity s_(r,nu)=sum_i (-1)^i h_(r+i) e_i^perp s_nu.
    # Ordinary Cauchy gives f_s=q^(3s) sum_i (-1)^i e_i(Q)
    #                      h_(r+i)(Q) h_(r-s-i)(Q*Q).
    # In the inverse Macdonald row from turn 6, after common factors
    # the five weights are (-1)^s e_s(Q) prod_{a in offsets[s]}[r+a].
    offsets = [(5,6,7),(2,6,7),(1,4,7),(1,2,6),(1,2,3)]
    elem = [Counter(map(sum,combinations(range(4),s))) for s in range(5)]
    mult = [1,2,3,4,3,2,1]
    den = {d:max(mult[d-j] for j in range(7) if 0<=d-j<=6) for d in range(13)}
    num = Counter()
    for j in range(7):
        p = Counter()
        for s in range(5):
            for i in range(5):
                exps = offsets[s]+tuple(range(i+1,i+4))
                sums = Counter(map(sum,combinations(exps,j)))
                sign = (-1)**(s+i+j)
                for a,x in elem[s].items():
                    for b,y in elem[i].items():
                        for e,v in sums.items():
                            p[s+i,3*s+j*(s+i)+a+b+e] += sign*x*y*v
        p = clean(p)
        for d,m in den.items():
            for _ in range(m-(mult[d-j] if 0<=d-j<=6 else 0)):
                p = factor(p,d)
        num.update(p)
    num = clean(num)
    for h in (1,1,1,1,2,3):
        num = divide_q(num,h)
    for d in den:
        while den[d]:
            p = divide_z(num,d)
            if p is None:
                break
            num = p
            den[d] -= 1
    # Replace z by z/q to remove the leading q^r.
    num = {(t,j-t):v for (t,j),v in num.items()}
    den = {d-1:m for d,m in den.items() if m}
    assert min(den)>=0 and min(j for t,j in num)>=0
    return num,den

num,den = rational()
N = sum(den.values())
M = N-1
assert max(t for t,j in num)<N
print("k=4 reduced U series: denominator, numerator terms, z-degree:",
      den,len(num),max(t for t,j in num),flush=True)

# Exact general inverse-row identity: u=q^r, v=q^j. By Lemma 3.6
# g(j-s)g(r+j+s) has the six factors involving v below. For j>=1
# the s>j terms vanish too, since g(-1)=g(-2)=g(-3)=0.
def binfactor(p,uvq):
    a = Counter(p)
    x,y,z = uvq
    for (i,j,k),v in p.items():
        a[i+x,j+y,k+z] -= v
    return clean(a)
identity = Counter()
for s,ofs in enumerate(((5,6,7),(2,6,7),(1,4,7),(1,2,6),(1,2,3))):
    p = {(0,0,i):(-1)**s*v for i,v in Counter(map(sum,combinations(range(4),s))).items()}
    for h in ofs:
        p = binfactor(p,(1,0,h))
    for h in (1,2,3):
        p = binfactor(p,(0,1,h-s))
        p = binfactor(p,(1,1,h+s))
    identity.update(p)
assert not clean(identity)

# Partial fractions in z at slope h have terms (1-z*q^h)^(-a).
# After smoothing by S and clearing (1-q)^M all residues are Laurent
# polynomials. At distance d, Taylor expansion through order m_h-1
# requires at most m_(h-d)+m_(h+d)+m_h-1 factors [d].
S = {}
for d in range(2,max(den)-min(den)+1):
    S[d] = max((den.get(h-d,0)+den.get(h+d,0)+m-1
                for h,m in den.items() if h-d in den or h+d in den),default=0)
sdeg = sum((d-1)*e for d,e in S.items())
# At q=0, each i<h shifts the valuation by (h-i)m_i; at infinity
# each i>h lowers degree by (i-h)m_i. Extra Taylor terms cannot
# worsen either bound, since q^a/(1-q^a) is bounded at both ends
# for a!=0. Thus the numerator offsets of ALL residues lie in [lo,hi].
lo = min([0]+[min(j-h*t for t,j in num)+sum((h-i)*m for i,m in den.items() if i<h)
              for h in den])
hi = max([15+sdeg]+[M+sdeg+max(j-h*t for t,j in num)-sum((i-h)*m for i,m in den.items() if i>h)
                     for h in den])
K = hi-lo+1
L = M-1+max(den.values())-1
# Assign each [d] in S to a distinct multiple of d among the two
# copies of [r]!, making F_r/S a positive product for large r.
used = Counter()
for d,m in sorted(S.items(),reverse=True):
    for _ in range(m):
        j = d
        while used[j]>=2:
            j += d
        used[j] += 1
cutoff = max(used)
print("smoothing powers, degree, factorial cutoff, lo, hi, K, Newton degree:",
      S,sdeg,cutoff,lo,hi,K,L,flush=True)

def smooth(p):
    for d,m in S.items():
        for _ in range(m):
            cum = list(accumulate(p+[0]*(d-1)))
            p = cum[:d]+[a-b for a,b in zip(cum[d:],cum)]
    return p

slopes = [h for h,m in den.items() for _ in range(m)]
prev = [[] for h in slopes]
byrow = {}
for (t,j),v in num.items():
    byrow.setdefault(t,{})[j] = v
rows = []
finite = Counter()
for r in range(max(K+L,cutoff)+1):
    p = [0]*(10*r+16)
    for j,v in byrow.get(r,{}).items():
        p[j] += v
    for a,h in enumerate(slopes):
        old = prev[a]
        p = p[:h]+[x+y for x,y in zip(p[h:],old)]+p[h+len(old):]
        prev[a] = p
    assert len(p)==10*r+16 and p==p[::-1]
    if r in (32,64):
        assert p[len(p)//2] == {32:9962316738933,64:20453296052085318}[r]
    if r>=3:
        if min(p)<0:
            print("NEGATIVE CORE ONLY",r,p.index(min(p)),min(p),flush=True)
            raise SystemExit
        finite["core degrees"] += len(p)
        finite["core zeros"] += p.count(0)
    if K<=r<=K+L:
        rows.append(smooth(p))
print("direct core counts through r =",max(K+L,cutoff),dict(finite),flush=True)

def heads(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

# From partial fractions [q^d]S U_r is a sum of products of
# binom(r+a-1,a-1) and truncated binom(d-hr-e+M-1,M-1).
# In each chamber the truncations are fixed, giving degree at most L.
# Symmetry reduces to d<6r+lo since deg(S U_r)=10r+15+sdeg.
assert 15+sdeg < 2*(K+lo)
stats = Counter()
bad = []
def rec(v,where):
    label = where[0]
    stats[label,(v>0)-(v<0)] += 1
    if v<0 and len(bad)<5:
        bad.append((where,v))

for m in range(6):
    for b in range(lo,hi):
        if m==0 and b<0:
            continue
        for a,v in enumerate(heads([p[m*(K+x)+b] for x,p in enumerate(rows)])):
            rec(v,("window",m,b,a))
    # r=K+x+y, d=mr+hi+x, covers hi<=d-mr<=r+lo-1.
    xd = [list(heads([rows[x+y][m*(K+x+y)+hi+x] for x in range(L+1-y)]))
          for y in range(L+1)]
    for a in range(L+1):
        for b,v in enumerate(heads([row[a] for row in xd[:L+1-a]])):
            rec(v,("gap",m,a,b))
print("k=4 all-r chamber certificate signs:",dict(stats),
      "negative differences (NOT counterexamples):",bad,flush=True)
```
