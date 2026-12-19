```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from fractions import Fraction

# Independent Ptolemy expansion in the original six Laurent coordinates.
T = ((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
S = ((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
def crosses(x,y):
    a,b=x
    c,d=y
    return a<c<b<d or c<a<d<b
assert not any(crosses(x,y) for x,y in combinations(S,2))
base = [64**j for j in range(6)]
def unpack(k):
    vals=[]
    for _ in base:
        x=(k+32)%64-32
        vals.append(x)
        k=(k-x)//64
    assert k==0
    return tuple(vals)

@lru_cache(None)
def P(x):
    i,j=x
    if j==i+1 or x==(0,8):
        return {0:1}
    if x in T:
        return {base[T.index(x)]:1}
    h=next(h for h in T if crosses(x,h))
    a,b=h
    out=Counter()
    for c,d in ((a,b),(b,a)):
        for y,s in P(tuple(sorted((i,c)))).items():
            for z,t in P(tuple(sorted((j,d)))).items():
                out[y+z-base[T.index(h)]]+=s*t
    return out

shifts = ((-1,-1,1,0,0,0),(0,-1,0,-1,0,0),(0,-1,0,-1,0,-1),
          (-1,0,0,0,0,-1),(0,-1,0,0,0,-1),(-1,0,0,0,0,0))
@lru_cache(None)
def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0

def specialized(pw,i,alpha,beta,gamma,delta,eps):
    A,m,n,B,C,F=pw
    t3,t4,t5=m+n-gamma,A+B+F-alpha,B+C+n-delta
    b4,b5=beta-m-n+i-C,eps-m-n+i
    out=0
    for p in range(min(m,6)+1):
        for q in range(min(B,6-p)+1):
            for r in range(min(C,6-p-q)+1):
                f=6-p-q-r
                if f>F:
                    continue
                l=p+r
                outer=ch(m,p)*ch(B,q)*ch(C,r)*ch(F,f)
                u=sum(ch(l,t)*ch(A,alpha-6+t)*ch(t4+l-t,b4+l)
                      for t in range(l+1))
                if not u:
                    continue
                for j in range(q+r+1):
                    for v in range(f+1):
                        J=j+v
                        z=gamma-p-J
                        out+=outer*u*ch(q+r,j)*ch(f,v)*ch(n,z)*ch(t3+J,i-z)*ch(t5+f-v,b5)
    return out

direct=Counter()
values=defaultdict(set)
example=None
minratio={}
controls = [(2,0,2,0,C,6-C) for C in range(7)]
controls += [(A,1,1,0,2,4) for A in range(4)]
controls += [(2,1,2,1,2,3),(3,2,2,1,2,2),(2,0,2,1,3,3),
             (3,1,3,1,2,4),(2,1,1,1,1,4)]
for pw in controls:
    A,m,n,B,C,F=pw
    offset=[sum(h*s[j] for h,s in zip(pw,shifts)) for j in range(6)]
    for j in range(6):
        assert sum(h*max(abs(unpack(k)[j]) for k in P(x))
                   for h,x in zip(pw,S)) < 31
    copies=[]
    for z,(h,x) in enumerate(zip(pw,S)):
        terms=[]
        for k,coef in P(x).items():
            ex=unpack(k)
            defect=ex[3]-shifts[z][3]+ex[5]-shifts[z][5]-(z==2)
            assert defect in (0,1)
            terms.append((defect,k,coef))
        copies.extend([terms]*h)
    # Prune only by the additive defect, never by the midpoint coefficient.
    buf=[{} for _ in range(7)]
    buf[0]={0:1}
    rem=sum(max(d for d,k,c in terms) for terms in copies)
    for terms in copies:
        rem-=max(d for d,k,c in terms)
        nxt=[defaultdict(int) for _ in range(7)]
        for D,row in enumerate(buf):
            for d,k,c in terms:
                if not (6-rem<=D+d<=6):
                    continue
                target=nxt[D+d]
                for y,a in row.items():
                    target[y+k]+=a*c
        buf=nxt
    poly=buf[6]
    for right,R in poly.items():
        L=poly.get(right-2*base[1],0)
        if not L:
            continue
        center=right-base[1]
        M=poly.get(center,0)
        xyz=unpack(center)
        alpha,wb,cc,gamma,ee,delta=[x-y for x,y in zip(xyz,offset)]
        beta=delta-alpha-cc
        i=wb-beta
        eps=ee+gamma+delta
        assert gamma+delta-n==6
        pools=(m+n-gamma,A+B+F-alpha,B+C+n-delta)
        profile=tuple(j for j,t in enumerate(pools,3) if t<0)
        if not profile:
            continue
        assert (L,M,R)==tuple(specialized(pw,i+o,alpha,beta,gamma,delta,eps)
                              for o in (-1,0,1)), (pw,xyz,L,M,R)
        D=M*M-L*R
        assert D>=0, ("Ptolemy-confirmed failure",pw,xyz,L,M,R,D)
        direct[profile]+=1
        values[profile].add(tuple(-v for v in pools if v<0))
        ratio=Fraction(M*M,L*R)
        if profile not in minratio or ratio<minratio[profile][0]:
            minratio[profile]=(ratio,pw,xyz,(L,M,R))
        if (pw,xyz)==((2,1,1,0,2,4),(1,-4,-2,1,-5,1)):
            example=(pw,xyz,pools,(L,M,R),D)
print("Independent Ptolemy controls:",len(controls))
for p in sorted(direct):
    print(p,"strict-or-weak passes:",direct[p],"deficits observed:",sorted(values[p]),
          "minimum exact ratio:",str(minratio[p][0]))
print("Triple-deficit control (powers, Laurent center, T345, LMR, determinant):",example)
assert example is not None and len(direct)==7

# Aggregate completed symbolic certificates, excluding the separate 13
# triple-deficit determinant polynomials from the Newton-basis counts.
stats=[
    (913,213,1276),(9272,3814,21072),(51932,28213,179487),(208380,131975,1018434),
    (58028,35866,509238),(289958,206699,2873194),(904816,696695,9866477),(2217875,1791430,26228517),
    (138694,81048,1030621),(580869,404782,4949738),(1546618,1183256,14495672),(3285406,2660917,33081573),
    (3832,2224,7546),(2132188,1109756,3350657),(10082,1718,13590)]
print("One/two-deficit totals (nonzero fibers, initially mixed/negative, positive basis coefficients):",
      tuple(map(sum,zip(*stats))))
```
