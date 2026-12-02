```python
from math import comb
import sympy as S

t, x = S.symbols("t x")
H = t**2/(1+t)
D = [t]  # coefficients of D(1+x)
def fcoef(j):
    u = sum(comb(6,j-i)*a for i,a in enumerate(D) if 0 <= j-i <= 6)
    v = sum(a*b for i,a in enumerate(D) for k,b in enumerate(D) if i+k in (j,j-1))
    return S.cancel(H*(int(j==0)+u)-v)

for j in range(1,5):
    D.append(S.cancel(-fcoef(j)/(H-2*t)))
assert all(fcoef(j)==0 for j in range(5))
A = [S.cancel(int(j==0)+H*comb(11,j)-
              sum(comb(6,j-i)*a for i,a in enumerate(D) if 0 <= j-i <= 6))
     for j in range(12)]
C = [fcoef(j) for j in range(5,11)]
E = S.lcm([S.denom(a) for a in A+C])
unit, factors = S.factor_list(E)
assert abs(unit)==1 and all(f in (t,t+1,t+2) for f,n in factors)

def cleared(row):
    # Convert x=s-1 to s, clearing E first; coefficients are in Z[t].
    row = [S.Poly(S.cancel(E*a),t,domain=S.ZZ) for a in row]
    return [sum(((-1)**(j-i)*comb(j,i)*row[j] for j in range(i,len(row))),
                S.Poly(0,t,domain=S.ZZ)) for i in range(len(row))]
A,C = cleared(A),cleared(C)
da,dc = (max(int(f.degree()) for f in row if not f.is_zero) for row in (A,C))
# PSC_i for first-column degrees (22,21): (21-i) rows from A,
# (22-i) from z^11*C. Include 3 excluded parameter values separately.
bound = 3+sum((21-i)*da+(22-i)*dc for i in range(22))
print("D(1+x) ascending:",[S.factor(a) for a in D])
print("E:",S.factor(E),"cleared degrees:",da,dc,"root-count bound:",bound,flush=True)

def ints(f): return [int(a) for a in f.all_coeffs()]
A,C = [[ints(f) for f in row] for row in (A,C)]
E = ints(S.Poly(E,t,domain=S.ZZ))

def field(p,d):
    q = p**d
    if d==1:
        return (0,1), lambda a,b:(a+b)%p, lambda a,b:a*b%p
    powers = [p**i for i in range(d)]
    digits = [tuple(a//v%p for v in powers) for a in range(q)]
    for tail in range(1,q):
        if tail%p==0: continue
        low = digits[tail]
        if S.Poly(x**d+sum(v*x**i for i,v in enumerate(low)),x,modulus=p).is_irreducible:
            break
    else: raise ArithmeticError("no irreducible modulus")
    if p==2:
        def mul(a,b):
            r = 0
            while b:
                if b&1: r ^= a
                b >>= 1
                a = ((a<<1)&(q-1)) ^ (tail if a&(q>>1) else 0)
            return r
        return low+(1,),lambda a,b:a^b,mul
    def add(a,b):
        return sum(((i+j)%p)*v for i,j,v in zip(digits[a],digits[b],powers))
    def mul(a,b):
        if a<p and b<p: return a*b%p
        u = [0]*(2*d-1)
        for i,v in enumerate(digits[a]):
            for j,w in enumerate(digits[b]): u[i+j] += v*w
        for i in reversed(range(d,2*d-1)):
            for j,v in enumerate(low): u[i-d+j] -= u[i]*v
        return sum((n%p)*v for n,v in zip(u,powers))
    return low+(1,),add,mul

def find_seed(p,d):
    q = p**d
    mod,add,mul = field(p,d)
    def sub(a,b): return add(a,mul(p-1,b))
    def inv(a):
        assert a
        b,n,r = a,q-2,1
        while n:
            if n&1: r = mul(r,b)
            b,n = mul(b,b),n>>1
        assert mul(r,a)==1
        return r
    def ev(f,c):
        r = 0
        for v in f: r = add(mul(r,c),v%p)
        return r
    def upd(v,u,w):
        # v <- v + u*z*w, in the fixed 23 slots, checking no degree overflow.
        assert not w[22]
        return [v[0]]+[add(a,mul(u,b)) for a,b in zip(v[1:],w)]
    def degree(v): return next((i for i in range(22,-1,-1) if v[i]),-1)
    one,zero = [1]+[0]*22,[0]*23
    for c in range(q):
        if c in {0,(-1)%p,(-2)%p}: continue
        K = inv(ev(E,c))
        h = mul(mul(c,c),inv(add(1,c)))
        a,b,v,e = [zero.copy() for _ in range(4)]
        for i,f in enumerate(A): a[2*i] = mul(K,ev(f,c))
        for i,f in enumerate(C): v[11+2*i] = mul(K,ev(f,c))
        for i in range(6): b[11+2*i] = ((-1)**(5-i)*comb(5,i))%p
        for i in range(23):
            tr = 2%p if i==0 else h if i==22 else 0
            e[i] = sub(tr,a[i])
        M = a,b,v,e
        w = []
        for j in range(22):
            top,bot = (a,v) if not j%2 else (v,a)
            if (degree(top),degree(bot))!=(22-j,21-j): break
            u = mul(top[22-j],inv(bot[21-j]))
            w.append(u)
            minus = mul(p-1,u)
            if not j%2: a,b = upd(a,minus,v),upd(b,minus,e)
            else: v,e = upd(v,minus,a),upd(e,minus,b)
        if len(w)!=22: continue
        assert all(w) and (a,b,v,e)==(one,zero,zero,one)
        for j,u in enumerate(w):
            if not j%2: b,e = upd(b,u,a),upd(e,u,v)
            else: a,v = upd(a,u,b),upd(v,u,e)
        assert (a,b,v,e)==M

        L,R = [0]*19,[0]*19
        vertices = []
        for j,u in enumerate(w):
            left = j%2==0
            T = L if left else R
            vertices.append((j%2,tuple(T)))
            T[0] = add(T[0],u)
            for i in range(2,19):
                rhs = mul(R[0],L[i-2]) if i%4>=2 else mul(L[0],R[i-2])
                T[i] = sub(rhs,R[i] if left else L[i])
                if left and i==2: T[1]=T[2]
        assert not any(L+R) and len(set(vertices))==22
        count = 0
        for j,(side,T) in enumerate(vertices):
            other = vertices[(j+1)%22][1]
            l,r = (T,other) if not side else (other,T)
            assert l[1]==l[2] and not r[1]
            for i in range(2,19):
                rhs = mul(r[0],l[i-2]) if i%4>=2 else mul(l[0],r[i-2])
                assert add(l[i],r[i])==rhs
                count += 1
        assert count==374
        print("q",q,"modulus constant first",mod,"c",c,"word",w,
              "zero edge; 374 zero residuals; 22 distinct",flush=True)
        return True
    print("q",q,"no admissible c peels fully",flush=True)
    return False

# A successful seed in characteristic p also certifies that none of
# the 22 PSCs is the zero polynomial over F_p. Thus q>bound is covered.
for p in (2,3,7):
    good,bad = [],[]
    d = 1
    while p**d<=bound:
        if p**d>=4 and not any(d%e==0 for e in good):
            (good if find_seed(p,d) else bad).append(d)
        d += 1
    assert good
    print("p",p,"seed degrees",good,"uncovered q",[p**e for e in bad],flush=True)
```
