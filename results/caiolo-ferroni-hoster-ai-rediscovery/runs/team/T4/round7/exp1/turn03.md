```python
from functools import cache
from math import comb, factorial, lcm, prod
import sympy as s

Q,u,v,w = s.symbols('Q u v w')
one = s.Poly(1,Q,domain=s.QQ)
zero = one*0
q = one*Q

@cache
def lines(k):
    return sum((q**i for i in range(k)), zero)

# A type (a,d,t) has radical dimension a and nonsingular dimension d.
# In even d, t is the split (+1) or nonsplit (-1) sign, including t=+1 in d=0.
# In odd d the two forms differ by a scalar up to isometry; keep t=0.
@cache
def hypers(T):
    a,d,t = T
    out = {}
    def put(U,count):
        if count:
            out[U] = out.get(U,zero) + count
    if a:
        put((a-1,d,t), lines(a)*q**d)
    if d%2:
        put((a+1,d-2,0), lines(d-1))
        for sign in (-1,1):
            put((a,d-1,sign), (q**(d-1)+sign*q**(d//2)).mul_ground(s.Rational(1,2)))
    elif d:
        shift = t*q**(d//2-1)
        put((a+1,d-2,t), lines(d-1)+shift)
        put((a,d-1,0), q**(d-1)-shift)
    assert sum(out.values(),zero)==lines(a+d)
    return out

@cache
def flats(T):
    layer = {T:one}
    result = {}
    dim = sum(T[:2])
    for k in range(dim+1):
        for U,c in layer.items():
            a,d,t = U
            if d==0 or d>=3 or (d==2 and t==1):
                result[U] = c
        if k<dim:
            nxt = {}
            for V,c in layer.items():
                for U,b in hypers(V).items():
                    nxt[U] = nxt.get(U,zero)+c*b
            layer = {U:c.exquo(lines(k+1)) for U,c in nxt.items()}
    return result

def add(out,f,weight,width):
    for i,fi in enumerate(f):
        val = weight*fi
        for j in range(width):
            out[i+j] += val

@cache
def aug(T,j):
    r = sum(T[:2])+j
    if not r:
        return (one,)
    out = [zero]*(r+1)
    for U,c in flats(T).items():
        for i in range(j+1):
            k = r-sum(U[:2])-i
            if k:
                add(out,aug(U,i),c*((-1)**(k+1)*comb(j,i)),k+1)
    assert out==out[::-1]
    return tuple(out)

def gamma(out):
    out = list(out)
    g = []
    for i in range(4):
        g.append(out[i])
        for j in range(7-2*i):
            out[i+j] -= g[-1]*comb(6-2*i,j)
    assert not any(out)
    return g

B,C = [],[]
top = (0,7,0)
for j in range(7):
    out = [zero]*7
    for U,c in flats(top).items():
        k = 7-sum(U[:2])-j
        if k>0:
            add(out,aug(U,j),c*(-1)**(k+1),k)
    B.append(gamma(out))
    out = [zero]*7
    add(out,aug((0,0,1),j),(-1)**(7-j),7-j)
    C.append(gamma(out))

assert [p.eval(3) for p in B[0]] == [1305750537,7442859879,7328891934,678000960]
assert [p.eval(25) for p in B[0]] == [4372570663690567016601562500,5679167106987228231562500000,647205191846900655731437500,8224846026690211444890000]
assert [p.eval(125) for p in B[5]] == [30763687625,1753530194656,7075648153937,1876584945186]
print("Exact degrees in q of Newton rows:",[[p.degree() for p in row] for row in B],flush=True)

# Expand on the full parameter orthant: h=7+u, n=7+u+v, q=3+w.
Z = s.Poly(1,u,v,domain=s.ZZ)
def bases(arg):
    return [(720//factorial(j))*prod((arg-i for i in range(j)),start=Z) for j in range(7)]

N,H = bases(Z*(7+u+v)),bases(Z*(7+u))
scale = lcm(*(int(c.q) for row in B+C for p in row for c in p.all_coeffs()))
fac = 720*scale
print("Integer scaling factor per gamma coefficient:",fac,flush=True)
def lifted(i):
    out = {}
    for j in range(7):
        for row,base in [(B[j],N[j]),(C[j],H[j])]:
            for (k,),c in row[i].shift(3).terms():
                c *= scale
                assert c.q==1
                for (a,b),d in base.terms():
                    mon = (a,b,k)
                    out[mon] = out.get(mon,0)+int(c)*int(d)
    return s.Poly.from_dict(out,(u,v,w),domain=s.ZZ)
g = [lifted(i) for i in range(4)]
d,c,b,a = g
D = (b*c)**2-4*a*c**3-4*d*b**3-27*(a*d)**2+18*(a*d)*(b*c)

for name,p in zip(('g0','g1','g2','g3','Delta'),[*g,D]):
    terms = p.terms()
    neg = [mon for mon,val in terms if val<0]
    mon,val = min(terms,key=lambda pair:pair[1])
    print(name,"degrees (u,v,w)",p.degree_list(),"nonzero,negative",len(terms),len(neg),
          "constant positive?",p.coeff_monomial(1)>0,
          "minimum fractional coefficient and monomial",s.Rational(val,fac**(4 if name=='Delta' else 1)),mon,flush=True)
expected = 2845751478854572241969246815875259603240695057055774012131470822337763429652357683778710844863320599226129038348
assert D.eval({u:0,v:0,w:22})==expected*fac**4
if any(val<0 for _,val in D.terms()):
    for lower in (5,9,25):
        shift = s.Poly(w+lower-3,u,v,w,domain=s.ZZ)
        # Shift only the q-coordinate, keeping u and v unchanged.
        def shifted_terms(p):
            bins = {}
            for (i,j,k),val in p.terms():
                bins.setdefault((i,j),{})[k,] = val
            for ij,col in bins.items():
                A = s.Poly.from_dict(col,(w,),domain=s.ZZ).shift(lower-3)
                yield from (val for _,val in A.terms())
        mins = [min(shifted_terms(p)) for p in [*g,D]]
        print("q threshold",lower,"all five coefficient minima positive?",[m>0 for m in mins],flush=True)
        if min(mins)>0:
            break
```
