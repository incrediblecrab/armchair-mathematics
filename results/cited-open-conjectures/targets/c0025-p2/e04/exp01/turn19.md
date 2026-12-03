```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import factorial, gcd, lcm, prod
from sympy import primerange

# Complete the alternating cases through A13, using the classified
# primitive groups of these degrees up to conjugacy in S_n. Splitting
# of a stabilizer class in A_n does not change D, but splitting of an
# element class can change D and is explicitly accounted for below.
def cycles(p):
    rem = set(range(len(p)))
    result = []
    while rem:
        j = min(rem)
        v = []
        while j in rem:
            rem.remove(j)
            v.append(j)
            j = p[j]
        result.append(v)
    return sorted(result,key=len)

def parity(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2

def conjugator_parity(cs):
    return parity(tuple(j for c in cs for j in c))

def cyc(n,*cs):
    p = list(range(n))
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return bytes(p)

def powers(p):
    ident = bytes(range(len(p)))
    t,ans = p,[ident]
    tr = p+bytes(range(len(p),256))
    while t!=ident:
        ans.append(t)
        t = t.translate(tr)
    return ans

def generate(gens):
    ident = bytes(range(len(gens[0])))
    els,seen = [ident],{ident}
    tabs = [g+bytes(range(len(g),256)) for g in gens]
    for v in els:
        for tr in tabs:
            w = v.translate(tr)
            if w not in seen:
                seen.add(w)
                els.append(w)
    return els

def parts(n,m=1):
    if not n:
        yield ()
    for j in range(m,n+1):
        for v in parts(n-j,j):
            yield (j,)+v

@lru_cache(None)
def block_partitions(mask,b):
    if not mask:
        return ((),)
    first = mask & -mask
    rest = [1<<j for j in range(mask.bit_length()) if (mask^first)>>j&1]
    ans = []
    for T in combinations(rest,b-1):
        L = first+sum(T)
        ans.extend((L,)+v for v in block_partitions(mask^L,b))
    return tuple(ans)

def primitive(n):
    if n==10:
        def mul(a,b):
            x,y,z,t = a%3,a//3,b%3,b//3
            return (x*z-y*t)%3+3*((x*t+y*z)%3)
        gs = [bytes([(a+1)%3+3*(a//3) for a in range(9)]+[9]),
              bytes([mul(4,a) for a in range(9)]+[9]),
              bytes([9]+[next(b for b in range(1,9) if mul(a,b)==2) for a in range(1,9)]+[0]),
              bytes([a%3+3*(-(a//3)%3) for a in range(9)]+[9])]
        full = generate(gs)
        assert len(full)==1440
        return [("M10",720,[g for g in full if not parity(g)])]
    if n in (11,12):
        gs = [cyc(n,list(range(11))),cyc(n,[2,6,10,7],[3,9,4,5])]
        if n==12:
            gs.append(cyc(n,[0,11],[1,10],[2,5],[3,7],[4,8],[6,9]))
        return [(f"M{n}",7920 if n==11 else 95040,generate(gs))]
    def norm(v):
        a = next(x for x in v if x%3)%3
        return tuple(a*x%3 for x in v)
    pts = sorted({norm(v) for v in product(range(3),repeat=3) if any(v)})
    gs = [bytes(pts.index(norm(f(*v))) for v in pts) for f in
          (lambda x,y,z:(y,z,x),lambda x,y,z:(x+y,y,z))]
    af = [bytes((x+1)%13 for x in range(13)),bytes(4*x%13 for x in range(13))]
    return [("L3(3)",5616,generate(gs)),("13:6",78,generate(af))]

def analyse(n):
    N = factorial(n)//2
    reps,normal,phi,weights,keys = [],[],[],[],{}
    split = {}
    tt = bytes([1,0]+list(range(2,n)))
    for s in sorted(parts(n),key=lambda s:lcm(*s)):
        if (n-len(s))%2:
            continue
        p = cyc(n,*[list(range(sum(s[:j]),sum(s[:j+1]))) for j in range(len(s))])
        pw = powers(p)
        k = len(pw)
        prim = [a for j,a in enumerate(pw) if gcd(j,k)==1]
        z = prod(a**b*factorial(b) for a,b in Counter(s).items())
        # For distinct odd cycle lengths the ordinary class splits. Its
        # two halves are one cyclic column iff a generator power crosses halves.
        split[s] = (len(s)==len(set(s)) and all(a%2 for a in s)
                    and all(not conjugator_parity(cycles(a)) for a in prim))
        for sign in range(1+int(split[s])):
            g = bytes(tt[p[tt[i]]] for i in range(n)) if sign else p
            w = factorial(n)//(z*(1+int(split[s])))
            norm,r = divmod(N*len(prim),w)
            assert not r
            keys[s,sign] = len(reps)
            reps.append(g)
            normal.append(norm)
            phi.append(len(prim))
            weights.append(w)
    def col(p):
        cs = cycles(p)
        s = tuple(map(len,cs))
        return keys[s,conjugator_parity(cs) if split[s] else 0]
    def subgroup_row(H):
        cnt = Counter(map(col,H))
        ans = []
        for j,(norm,ph) in enumerate(zip(normal,phi)):
            m,r = divmod(cnt[j]*norm,len(H)*ph)
            assert not r
            ans.append(m)
        return ans
    x = []
    for j,g in enumerate(reps):
        row = subgroup_row(powers(g))
        assert not any(row[j+1:])
        w,r = divmod(N-sum(z*m for z,m in zip(x,row)),row[j])
        assert not r and w==weights[j]
        x.append(w)
    assert sum(x)==N

    out = []
    def test(name,row):
        assert row[0]>1 and sum(w*m for w,m in zip(x,row))==N
        omitted = [(j,tuple(map(len,cycles(reps[j]))),w)
                   for j,(m,w) in enumerate(zip(row,x)) if m==0]
        D = sum(w for _,_,w in omitted)
        out.append((Fraction(D,N),name,row[0],D))
        if 325*D<=89*N:
            print("CANDIDATE",n,name,"index",row[0],"cyclic columns",omitted,
                  "D",D,"margin",89*N-325*D,flush=True)
    for k in range(1,(n+1)//2):
        row = []
        for g in reps:
            f = [1]+[0]*n
            for c in cycles(g):
                d = len(c)
                for j in range(n,d-1,-1):
                    f[j] += f[j-d]
            row.append(f[k])
        test(f"{k}-subset",row)
    for b in range(2,n):
        if n%b:
            continue
        O = block_partitions((1<<n)-1,b)
        assert len(O)==factorial(n)//(factorial(b)**(n//b)*factorial(n//b))
        row = []
        for g in reps:
            im = [0]
            for j in g:
                im += [t|(1<<j) for t in im]
            row.append(sum(all(im[t] in part for t in part) for part in O))
        test(f"{n//b} blocks of {b}",row)
    for name,h,H in primitive(n):
        assert len(H)==h
        test(name,subgroup_row(H))
    print("A"+str(n),"cyclic columns",len(x),"maximal rows up to S_n conjugation",
          [(r[1],r[2],r[3]) for r in out],"minimum",min(out),flush=True)

for n in (10,11,12,13):
    analyse(n)

# Audit the order-bounded part of the scan separately from library coverage.
limit = 3_000_000
params = []
for p in primerange(2,210):
    q = p
    while q*(q*q-1)//gcd(2,q-1)<=limit:
        if q>=4:
            params.append(q)
        q *= p
assert 210*(210**2-1)//2>limit and max(params)<4096
other = {
    "A7":2520,"A8":20160,"A9":181440,"A10":1814400,
    "L3(3)":5616,"L3(4)":20160,"L3(5)":372000,"L3(7)":1876896,
    "U3(3)":6048,"U3(4)":62400,"U3(5)":126000,"Sp4(3)/Z":25920,
    "Sp4(4)":979200,"Sp6(2)":1451520,"Sz(8)":29120,
    "M11":7920,"M12":95040,"M22":443520,"J1":175560,"J2":604800,
}
assert max(other.values())<=limit
print("Through order",limit,":",len(params),"PSL2 parameters,",
      len(params)-1,"isomorphism types (q=4,5 coincide), plus",len(other),
      "other simple groups =",len(params)-1+len(other),"nonabelian simple groups.")
print("Tits equality certificate:",359424+1797120+2764800,
      Fraction(359424+1797120+2764800,17971200),
      89*17971200-325*(359424+1797120+2764800))
```
