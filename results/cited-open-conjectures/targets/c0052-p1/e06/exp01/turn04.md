```python
from functools import cache
from fractions import Fraction as F
from math import comb

# Match two features of the failing degree-81 input: its mean X exponent
# divided by 81, and the variance of its roots on (v,v-1,v+1).
# The latter is invariant under the translation and rescaling used in
# turn 3 once the Y,Z intercept gap is fixed at 2.
target_x = F(40,81)
target_var = F(45*36,81**2*64)
families = ((1,2,3,3,4,5), (1,8,9), (2,4,12))
R = max(map(max,families))
C = [comb(2*k,k)//(k+1) for k in range(R+1)]

# Raw moment transfer at (1,1,1), independently of the determinant DP.
# fx,fo: first derivatives of U,V under x=exp(t).
# g: first derivative of V under (x,y,z)=(1,exp(t),exp(-t)).
# hx,ho: second derivatives of U,V under that same perturbation.
fx,fo,g,hx,ho = [1],[0],[1],[0],[1]
def convat(a,b,k):
    return sum(a[i]*b[k-i] for i in range(k+1))
for k in range(R):
    fx.append(2*convat(C,fo,k))
    fo.append(convat(C,fx,k)+convat(C,fo,k))
    g.append(-convat(C,g,k))
    hx.append(2*convat(C,ho,k)-2*convat(g,g,k))
    ho.append(convat(C,hx,k)+convat(C,ho,k))
g2 = [convat(g,g,k) for k in range(R+1)]

@cache
def cp(n,k):
    if n==0:
        return int(k==0)
    return n*comb(n+2*k,k)//(n+2*k)

@cache
def transfer(n,r):
    def coeff(m,arr):
        return sum(cp(m,r-k)*arr[k] for k in range(r+1))
    return (cp(n,r),coeff(n-1,fx),coeff(n-1,fo),
            coeff(n-1,hx),coeff(n-1,ho),coeff(n-2,g2) if n>=2 else 0)

def moments(word):
    # T = count; A = sum raw x exponent; B = sum (raw y - raw z)^2.
    n,T,A,B = 1,1,1,0
    for r in word:
        K,I,J,H,L,G = transfer(n,r)
        O = n*T-A
        T,A,B = K*T,I*A+J*O,H*A+L*O+G*(B-O)
        n += r
    return n,T,A,B

assert moments((2,2)) == (5,18,30,56)

def match(word):
    n,T,A,B = moments(word)
    assert n==163
    x = F(A-T,162*T)
    variance = F(2*(n*T-A)-B,324*T)
    score = (x-target_x)**2+(variance-target_var)**2
    return score,x,variance

def word_for(macro,mask):
    return sum((macro[::-1] if mask>>i&1 else macro for i in range(9)),())

@cache
def factors(a,r):
    n = a+r
    ans = []
    for h in range(min(r,n//2)+1):
        o = comb(n-h-1,h-1) if h else 0
        ans.append((comb(n-h,h)+o,o))
    return ans

def insert(P,N,r):
    d,e = N//2,N%2
    D = (N+r)//2
    Q = [[0]*(D-i+1) for i in range(D+1)]
    for i,row in enumerate(P):
        X = factors(2*i+1-e,r)
        for j,c in enumerate(row):
            if not c:
                continue
            Y = factors(2*j+e,r)
            Z = factors(2*(d-i-j)+e,r)
            for h,(cx,ox) in enumerate(X):
                dest = Q[i+(r+1-e)//2-h]
                for k in range(max(0,r-h-len(Z)+1),min(r-h,len(Y)-1)+1):
                    cy,oy = Y[k]
                    cz,oz = Z[r-h-k]
                    det = ((cx-ox)*cy-cx*oy)*cz-cx*cy*oz
                    if det:
                        dest[j+(r+e)//2-k] += c*det
    return Q

assert insert(insert([[1]],0,2),2,2)==[[1,10,1],[3,3],[0]]

def exact_slice(a):
    d = len(a)-1
    assert a==a[::-1] and a[0]>0
    p = a
    if d%2:
        p = [a[0]]
        for c in a[1:-1]:
            p.append(c-p[-1])
        assert a[-1]==p[-1]
    if len(p)==1:
        return d,0
    def sign(v):
        return (v>0)-(v<0)
    def at(k,b):
        # Sign of p(-k/2^b), evaluated entirely over integers.
        n = p[-1]
        shift = 0
        for c in reversed(p[:-1]):
            shift += b
            n = (c<<shift)-k*n
        return sign(n)
    bound = 2+max(0,max((abs(c).bit_length()-p[0].bit_length()+j)//j
                         for j,c in enumerate(p[1:],1) if c))
    for bits in (2,4,6,8):
        prev = at(1,0)
        if not prev:
            break
        changes = 0
        for h in range(bound):
            for k in range((1<<bits)-1,(1<<(bits-1))-1,-1):
                sg = at(k,h+bits)
                if sg:
                    changes += sg!=prev
                    prev = sg
        changes += prev!=sign(p[0])
        if changes==d//2:
            return d,bits  # distinct interior roots, reciprocal partners, forced -1
    import sympy as S
    t = S.symbols('t')
    f = S.Poly.from_list(a[::-1],t,domain=S.ZZ)
    counts = []
    for h,m in f.sqf_list()[1]:
        chain = h.sturm()
        def variation(neg):
            signs = [S.sign(q.LC())*(-1 if neg and q.degree()%2 else 1) for q in chain]
            return sum(u!=v for u,v in zip(signs,signs[1:]))
        counts.append((h.degree(),m,variation(True),variation(False)))
    return sum(m*(u-v) for _,m,u,v in counts),counts

print("Exact targets (mean X fraction, centered diagonal root variance):",target_x,target_var)
for macro in families:
    ranked = sorted((match(word_for(macro,mask)),mask) for mask in range(512))
    (score,x,var),mask = ranked[0]
    word = word_for(macro,mask)
    print("macro, selected mask (bit 0 first; 1=reverse), 10^-6 floors of x,var,score,worst score:",
          macro,mask,*((v*10**6).__floor__() for v in (x,var,score,ranked[-1][0][0])),flush=True)
    N,P = 0,[[1]]
    for r in word:
        P = insert(P,N,r)
        N += r
    n,T,A,B = moments(word)
    assert sum(map(sum,P))==T
    assert sum((2*i+1)*sum(row) for i,row in enumerate(P))==A
    assert sum(4*(2*j+i-81)**2*c for i,row in enumerate(P) for j,c in enumerate(row))==B
    P = insert(P,N,2)
    assert sum(map(sum,P))==moments(word+(2,))[1]
    nonzero = roots = 0
    methods = {}
    for i,a in enumerate(P):
        if not any(a):
            continue
        cnt,cert = exact_slice(a)
        if cnt!=len(a)-1:
            print("ACTUAL SLICE FAILURE: ordered word, i, ascending coefficients, degree, "
                  "real count with multiplicity, square-free Sturm records",
                  word+(2,),i,a,len(a)-1,cnt,cert,flush=True)
            raise SystemExit
        methods[str(cert)] = methods.get(str(cert),0)+1
        nonzero += 1
        roots += cnt
    print("actual word = selected prefix followed by 2; N, nonzero full slices, certified roots, "
          "sign-grid bits or fallback records:",164,nonzero,roots,methods,flush=True)
```
