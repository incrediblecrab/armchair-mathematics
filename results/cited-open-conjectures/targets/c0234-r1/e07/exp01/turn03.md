```python
from math import comb
import sympy as S

# Bound the exceptional parameter set without factoring enormous rational words.
# Compute a common denominator for the two polynomials in the first column.
t = S.symbols("t")
H = t**2/(1+t)
D = [t]
def coeffF(j):
    u = sum(comb(6,j-i)*a for i,a in enumerate(D) if 0 <= j-i <= 6)
    v = sum(a*b for i,a in enumerate(D) for k,b in enumerate(D) if i+k in (j,j-1))
    return S.cancel(H*((j==0)+u)-v)
for j in range(1,5):
    D.append(S.cancel(-coeffF(j)/(H-2*t)))
assert all(coeffF(j)==0 for j in range(5))
A = [S.cancel(int(j==0)+H*comb(11,j)-
              sum(comb(6,j-i)*a for i,a in enumerate(D) if 0 <= j-i <= 6))
     for j in range(12)]
C = [coeffF(j) for j in range(5,11)]
E = S.lcm([S.denom(a) for a in A+C])
degA,degC = [max(S.Poly(S.cancel(E*a),t,domain=S.ZZ).degree() for a in row)
             for row in (A,C)]
print("D(1+x) =", [S.factor(a) for a in D])
print("common denominator =",S.factor(E),"cleared parameter degrees A,C =",degA,degC)

# The i-th principal subresultant of E*M11,E*M21 has 21-i rows
# from M11 and 22-i from M21. Nonzero PSCs for i=0..21 characterize
# a full Euclidean staircase. Each is generically nonzero in p=2,3,7
# by the full peels already checked in F4,F27,F49, respectively.
bound = int(3+sum((21-i)*degA+(22-i)*degC for i in range(22)))
print("upper bound on number of excluded c, including 0,-1,-2 =",bound)

def field(p,d):
    q = p**d
    powers = [p**i for i in range(d)]
    x = S.symbols("x")
    digits = [tuple(a//v%p for v in powers) for a in range(q)]
    for tail in range(1,q):
        if tail%p==0: continue
        low = digits[tail]
        if not S.Poly(x**d+sum(v*x**i for i,v in enumerate(low)),x,modulus=p).is_irreducible:
            continue
        def xtimes(a):
            if p==2:
                return ((a<<1)&(q-1)) ^ (tail if a&(q>>1) else 0)
            v = digits[a]
            return sum((((v[i-1] if i else 0)-v[-1]*low[i])%p)*powers[i] for i in range(d))
        a,exp = 1,[]
        while True:
            exp.append(a)
            a = xtimes(a)
            if a==1: break
        if len(exp)==q-1: break
    else: raise ArithmeticError("no primitive modulus")
    log = [-1]*q
    for i,a in enumerate(exp): log[a] = i
    exp *= 2
    def add(a,b):
        if p==2: return a^b
        return sum(((i+j)%p)*v for i,j,v in zip(digits[a],digits[b],powers))
    def mul(a,b): return exp[log[a]+log[b]] if a and b else 0
    def inv(a):
        assert a
        return exp[q-1-log[a]]
    return low+(1,),add,mul,inv

def find_witness(p,d):
    mod,add,mul,inv = field(p,d)
    def sub(a,b): return add(a,mul(p-1,b))
    def trim(v):
        while v and not v[-1]: v.pop()
        return v
    def plus(v,w):
        t = [0]*max(len(v),len(w))
        t[:len(v)] = v
        for i,a in enumerate(w): t[i] = add(t[i],a)
        return trim(t)
    def scale(v,a): return trim([mul(a,b) for b in v])
    def minus(v,w): return plus(v,scale(w,p-1))
    def times(v,w):
        if not v or not w: return []
        r = [0]*(len(v)+len(w)-1)
        for i,a in enumerate(v):
            for j,b in enumerate(w):
                r[i+j] = add(r[i+j],mul(a,b))
        return trim(r)
    def sh(v,n): return [0]*n+v if v else []
    def inz(v):
        a = [0]*(2*len(v))
        a[::2] = v
        return trim(a)
    basis = [[1]]
    for j in range(5): basis.append(times(basis[-1],[p-1,1]))
    B = basis[5]
    for c in range(p,p**d):
        h = mul(mul(c,c),inv(add(1,c)))
        der = sub(h,add(c,c))
        D = [c]
        def F(): return plus([h],sh(times(minus(sh([h],5),D),D),1))
        for j in range(1,5):
            f = 0
            for i,a in enumerate(F()):
                if i>=j: f = add(f,mul(comb(i,j)%p,a))
            D = minus(D,scale(basis[j],mul(f,inv(der))))
        C,rem = [],F()
        while len(rem)>=len(B):
            r,u = len(rem)-len(B),rem[-1]
            C = plus(C,sh([u],r))
            rem = minus(rem,sh(scale(B,u),r))
        assert not rem
        M = (inz(plus([1],sh(minus(sh([h],5),D),6))),sh(inz(B),11),
             sh(inz(C),11),inz(plus([1],sh(D,6))))
        a,b,v,e = M
        assert minus(times(a,e),times(b,v))==[1]
        w = []
        for j in range(22):
            top,bot = (a,v) if not j%2 else (v,a)
            if (len(top),len(bot))!=(23-j,22-j): break
            u = mul(top[-1],inv(bot[-1]))
            w.append(u)
            if not j%2: a,b = minus(a,sh(scale(v,u),1)),minus(b,sh(scale(e,u),1))
            else: v,e = minus(v,sh(scale(a,u),1)),minus(e,sh(scale(b,u),1))
        if len(w)!=22: continue
        assert all(w) and (a,b,v,e)==([1],[],[],[1])
        for j,u in enumerate(w):
            if not j%2: b,e = plus(b,sh(scale(a,u),1)),plus(e,sh(scale(v,u),1))
            else: a,v = plus(a,sh(scale(b,u),1)),plus(v,sh(scale(e,u),1))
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
        print("q",p**d,"modulus constant first",mod,"c",c,"word",w,
              "endpoints both zero; residuals",count,"distinct",len(set(vertices)),flush=True)
        return True
    return False

# Field embeddings handle multiples of successful degrees; check only the
# remaining extension degrees under the bound in the three characteristics.
known_good = {2:{2,5},3:{3},7:{2}}
known_failed = {2:{3},3:{2},7:{1}}
for p in (2,3,7):
    d = 1
    while p**d <= bound:
        if p**d>=4 and d not in known_failed[p] and not any(d%e==0 for e in known_good[p]):
            if find_witness(p,d): known_good[p].add(d)
            else: known_failed[p].add(d)
        d += 1
    print("p",p,"small successful seed degrees",sorted(known_good[p]),
          "small degrees with no admissible success",sorted(known_failed[p]))
```
