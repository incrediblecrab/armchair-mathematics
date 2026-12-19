```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb

seed = ((0,3),(3,6),(0,6),(1,3),(4,6),(6,8))
diags = ((1,5),(1,7),(1,8),(2,4),(2,5),(5,7))
units = [256**i for i in reversed(range(6))]
bias = 128*sum(units)

def pack(es):
    return sum(e*u for e,u in zip(es,units))

def exponent(k,j):
    return ((k+bias)//units[j])%256-128

def mul(f,g):
    out = defaultdict(int)
    for k,w in g.items():
        for l,v in f.items():
            out[k+l] += v*w
    return dict(out)

@cache
def p(i,j):
    if j==i+1 or (i,j)==(0,8):
        return {0:1}
    if (i,j) in seed:
        return {units[seed.index((i,j))]:1}
    for t,(k,l) in enumerate(seed):
        if i<k<j<l or k<i<l<j:
            a,b,c,d=sorted((i,j,k,l))
            out=defaultdict(int)
            for q in (mul(p(a,b),p(c,d)),mul(p(a,d),p(b,c))):
                for e,v in q.items(): out[e-units[t]]+=v
            return dict(out)
    raise ValueError((i,j))

factors=[]
for chord in diags:
    f=p(*chord)
    low=min(exponent(e,0) for e in f)
    factors.append({e:v for e,v in f.items() if exponent(e,0)==low})

# Check a formula for the WHOLE minimum-a face of the xy-flipped seed.
# After its Laurent shift the numerator on that face factors as
# (1+b)^(A+E) (1+c)^B (b+cx)^I [by(1+c)+cz(1+b)]^F.
total_terms=total_rows=total_triples=0
for N in (1,2,3):
    widths=[]
    for r in range(3):
        for s in range(3):
            A,B,C,D,E,F = N,2*N+r,3*N,N+s,2*N+s,3*N+r
            I=A+B+C+D+E
            direct={0:1}
            for f,n in sorted(zip(factors,(A,B,C,D,E,F)),key=lambda fn:len(fn[0])):
                for _ in range(n): direct=mul(direct,f)
            expected={}
            b_rows=b_triples=0
            closest=None
            for u in range(I+1):
                for v in range(F+1):
                    width=A+E+v
                    binoms=[comb(width,h) for h in range(width+1)]
                    for k in range(B+F-v+1):
                        scalar=comb(I,u)*comb(F,v)*comb(B+F-v,k)
                        key=pack((-I,B+C-u-v,u+v+k-B-C-F,u-D-E,-A-E-v,v-B-F))
                        for h,n in enumerate(binoms):
                            e=key+h*units[1]
                            assert e not in expected
                            expected[e]=scalar*n
                        b_rows+=1
                        b_triples+=max(0,width-1)
                        if width>=2:
                            h=width//2
                            ratio=Fraction(binoms[h]**2,binoms[h-1]*binoms[h+1])
                            if closest is None or ratio<closest: closest=ratio
            assert expected==direct
            total_terms+=len(direct)
            total_rows+=b_rows
            total_triples+=b_triples
            widths.append((r,s,A+E+F,str(closest)))
    print("N",N,"(r,s,largest b-width,minimum face ratio)",widths,flush=True)
print("27 entire faces: terms, distinct b rows, positive-endpoint b triples",
      total_terms,total_rows,total_triples)
```
