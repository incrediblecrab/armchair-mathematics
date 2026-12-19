```python
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import reduce, lru_cache
from math import gcd, isqrt, log
from time import monotonic
import numpy as np
import sympy as s

x = s.Symbol("x")
start = monotonic()
R, r = F(25,9), F(3,5)

# Bounds for Newton sums of the roots and of the inverse roots.
# The same log-simplex vertex maximizes each of these convex sums.
P = [0]+[int(2*(R**k+2*r**k)) for k in range(1,5)]
I = [0]+[int(2*(1/R**k+2/r**k)) for k in range(1,5)]
print("forward/inverse Newton bounds", P[1:], I[1:], flush=True)

def outside(c):
    w = [z*3**(6-i)*5**i for i,z in enumerate(c)][::-1]
    while len(w)>1:
        u,v = w[0],w[-1]
        if abs(u)<=abs(v):
            return False
        w = [u*h-v*j for h,j in zip(w[:-1],w[:0:-1])]
        g = reduce(gcd,w)
        w = [h//g for h in w]
    return True

def cutoffs(c):
    D = 1<<35
    centers = [(round(z.real*D),round(z.imag*D)) for z in np.roots(c)]
    disks = []
    M,E = F(1),F(1)
    for u,v in centers:
        a = [(1,0)]
        for i,k in enumerate(c[1:],1):
            b = [(h*u-j*v,h*v+j*u) for h,j in a]+[(0,0)]
            b[0] = (b[0][0]+k*D**i,b[0][1])
            for l,(h,j) in enumerate(a,1):
                b[l] = (b[l][0]+h,b[l][1]+j)
            a = b
        for H in (4,16,64,256,1024,4096,16384):
            if H*max(map(abs,a[1])) > sum((abs(h)+abs(j))*H**i
                                            for i,(h,j) in enumerate(a) if i!=1):
                break
        else:
            raise ArithmeticError(("uncertified root",c,u,v))
        for w,z,J in disks:
            assert (u-w)**2+(v-z)**2>(H+J)**2
        disks.append((u,v,H))
        L = isqrt(u*u+v*v)
        lo,hi = F(L-H,D),F(L+1+H,D)
        assert hi<1 or lo>1, (c,lo,hi)
        M *= max(1,lo)
        E /= 1-(hi if hi<1 else 1/lo)
    assert M>1
    def cutoff(k):
        a = max(0,int(k*log(float(E))/log(float(M))))
        target = E**k
        while M**(a+1)<=target:
            a+=1
        while M**a>target:
            a-=1
        return a
    return cutoff(2),cutoff(8)

survivors = []
prune = Counter()
for a in range(P[1]+1):
    for e in range(-I[1],I[1]+1):
        for b in range(-23,24):
            if abs(a*a-2*b)>P[2]:
                continue
            for d in range(-21,22):
                if abs(e*e-2*d)>I[2] or (a==e and b==d):
                    continue
                q,t = 3*a*b-a**3,3*e*d-e**3
                low = max(-31,-((P[3]-q)//3),-((I[3]-t)//3))
                high = min(31,(P[3]+q)//3,(I[3]+t)//3)
                for c in range(low,high+1):
                    if (a,c,e)<(0,0,0):
                        continue
                    fp,fm = 2+b+d+a+c+e,2+b+d-a-c-e
                    if min(fp,fm)<=0:
                        continue
                    if abs(a**4-4*a*a*b+2*b*b+4*a*c-4*d)>P[4]:
                        continue
                    if abs(e**4-4*e*e*d+2*d*d+4*e*c-4*b)>I[4]:
                        continue
                    co = (1,a,b,c,d,e,1)
                    neg = (1,-a,b,-c,d,-e,1)
                    copies = 1+(co!=neg)
                    prune["after Newton/endpoint/reciprocity filters"]+=copies
                    if not outside(co):
                        continue
                    prune["outside 3/5"]+=copies
                    f = s.Poly.from_list(co,x,domain=s.ZZ)
                    if f.intervals():
                        continue
                    prune["no real root"]+=copies
                    if not f.is_irreducible:
                        continue
                    A,L = cutoffs(co)
                    survivors.append((co,A,L,fp,fm))
                    if co!=neg:
                        survivors.append((neg,A,L,fm,fp))
    print("enumerated |a| through",a,"survivors",len(survivors),
          "seconds",round(monotonic()-start,1),flush=True)

def cls(u,v):
    if u==v and u<=2:
        return "equal small endpoints"
    return "one small endpoint" if min(u,v)<=2 else "both endpoints >2"

counts = Counter(cls(u,v) for _,_,_,u,v in survivors)
assert sum(u==v==1 for _,_,_,u,v in survivors)==55
assert sum(u==v==2 for _,_,_,u,v in survivors)==79
print("exact full-box counts",dict(prune),dict(counts),flush=True)
print("worst ordinary and ratio windows",
      [max(survivors,key=lambda row:row[i]) for i in (1,2)],flush=True)

K = max(L for _,_,L,_,_ in survivors)
primes = list(s.primerange(3,2*K+2))
rows = []
def oddparts(j,h,ps,first):
    if j>1:
        rows.append((h,j,ps))
    for i in range(first,len(primes)):
        p = primes[i]
        g,k = h*((p-1)//2),j*p
        if g>K:
            break
        while g<=K:
            oddparts(k,g,ps+(p,),i+1)
            g,k = g*p,k*p

oddparts(1,2,(),0)
j,h = 2,1
while h<=K:
    oddparts(j,h,(2,),0)
    j,h = j*2,h*2
rows.sort()
costs = [h for h,_,_ in rows]
maxj = max(j for _,j,_ in rows)
info = {}
edges = []
for h,j,ps in rows:
    ph = h*(1<<len(ps))//2
    jp = ps[0] if len(ps)==1 else 1
    jm = (0 if j==2 else 1 if j%2 else jp if j%4==0 else
          ps[1] if len(ps)==2 else 1)
    pos,neg = [j],[]
    for p in ps:
        pos,neg = pos+[d//p for d in neg],neg+[d//p for d in pos]
        k = j
        while k%p==0:
            k//=p
            if k>1 and not (p==2 and j==2*k and k%2):
                edges.append((j,k))
    info[j] = (h,ph,jp,jm,pos,neg)
assert len(rows)==len(info)
edges = sorted((max(info[j][0],info[k][0]),j,k) for j,k in edges)
ecosts = [h for h,_,_ in edges]
print("global window",len(rows),"indices; largest index",maxj,
      "largest totient",max(z[1] for z in info.values()),
      "unequal-totient prime-power-ratio edges",len(edges),flush=True)

def evalf(c,t):
    v=0
    for a in c:
        v=v*t+a
    return v

def point(c):
    for t in range(40,220):
        p=evalf(c,t)
        if p>maxj and s.isprime(p):
            return t,p
    for t in range(32,512):
        p=int(max(s.factorint(evalf(c,t))))
        if p>maxj:
            return t,p
    raise ArithmeticError(("no fingerprint prime",c))

@lru_cache(None)
def cyclo(j):
    from sympy.polys.specialpolys import dup_zz_cyclotomic_poly
    return s.Poly.from_list(dup_zz_cyclotomic_poly(j,s.ZZ),x,domain=s.ZZ)

stats = defaultdict(Counter)
def check(c,A,L,u,v):
    st = stats[cls(u,v)]
    t,p = point(c)
    assert evalf(c,t)%p==0
    ti = pow(t,-1,p)
    powers,values = {},{}
    def fingerprint(j):
        if j in values:
            return values[j]
        num,den,mult = 1,1,0
        for ds,sgn in ((info[j][4],1),(info[j][5],-1)):
            for d in ds:
                if d not in powers:
                    z = (pow(t,d,p)-1)%p
                    powers[d] = (z,0) if z else (d*ti%p,1)
                w,z = powers[d]
                mult += sgn*z
                if sgn==1:
                    num=num*w%p
                else:
                    den=den*w%p
        assert mult>=0
        values[j]=0 if mult else num*pow(den,-1,p)%p
        return values[j]

    def exact(j,k):
        st["fingerprint matches"]+=1
        f = s.Poly.from_list(c,x,domain=s.ZZ)
        if not (cyclo(j).rem(f)+cyclo(k).rem(f)).is_zero:
            return
        S = cyclo(j)+cyclo(k)
        delta = abs(info[j][1]-info[k][1])
        C = S.gcd(s.Poly(x**delta-1,x,domain=s.ZZ))
        Q = S.exquo(C*f)
        assert delta>0 and C*f*Q==S and Q.degree()>0 and abs(Q.TC())==2
        print("COUNTEREXAMPLE",j,k,"f",c,"C",C.as_expr(),"Q",Q.as_expr(),flush=True)
        st["certified hits"]+=1

    short = []
    keys = set()
    for _,j,_ in rows[:bisect_right(costs,A)]:
        _,ph,jp,jm,_,_ = info[j]
        key = (jp%u,jm%v)
        short.append((j,ph,key))
        keys.add(key)
    seen,ns,nph = defaultdict(list),Counter(),Counter()
    for j,ph,key in short:
        opp = (-key[0]%u,-key[1]%v)
        if opp not in keys:
            continue
        z = fingerprint(j)
        st["short window endpoint-compatible unequal-degree pairs"]+=ns[opp]-nph[opp,ph]
        for k in seen.get((opp,-z%p),()):
            if info[k][1]!=ph:
                exact(j,k)
        seen[key,z].append(j)
        ns[key]+=1
        nph[key,ph]+=1
    for _,j,k in edges[bisect_right(ecosts,A):bisect_right(ecosts,L)]:
        if (info[j][2]+info[k][2])%u or (info[j][3]+info[k][3])%v:
            continue
        st["additional endpoint-compatible ratio pairs"]+=1
        if (fingerprint(j)+fingerprint(k))%p==0:
            exact(j,k)
    st["fingerprints"]+=len(values)
    st["completed sextics"]+=1

for i,row in enumerate(survivors,1):
    check(*row)
    if i%1000==0:
        print("completed resultant/residue search for",i,"of",len(survivors),
              "seconds",round(monotonic()-start,1),flush=True)
assert sum(q["completed sextics"] for q in stats.values())==len(survivors)
for label in sorted(stats):
    print(label,dict(stats[label]),"certified hits",stats[label]["certified hits"])
print("FULL UNEQUAL-DEGREE SEXTIC SEARCH COMPLETE",round(monotonic()-start,1),"seconds")
```
