```python
from functools import cache
from fractions import Fraction as F
from math import comb

macros = ((1,2,3,3,4,5), (1,8,9), (2,4,12))
target_x, target_var = F(40,81), F(5,1296)
R = max(map(max,macros))
C = [comb(2*k,k)//(k+1) for k in range(R+1)]

def conv(a,b,k):
    return sum(a[i]*b[k-i] for i in range(k+1))

fx,fo,g,hx,ho = [1],[0],[1],[0],[1]
for k in range(R):
    fx.append(2*conv(C,fo,k))
    fo.append(conv(C,fx,k)+conv(C,fo,k))
    g.append(-conv(C,g,k))
    hx.append(2*conv(C,ho,k)-2*conv(g,g,k))
    ho.append(conv(C,hx,k)+conv(C,ho,k))
g2 = [conv(g,g,k) for k in range(R+1)]

@cache
def cp(n,k):
    return int(k==0) if n==0 else n*comb(n+2*k,k)//(n+2*k)

@cache
def transfer(n,r):
    def coeff(m,arr):
        return sum(cp(m,r-k)*arr[k] for k in range(r+1))
    return (cp(n,r),coeff(n-1,fx),coeff(n-1,fo),
            coeff(n-1,hx),coeff(n-1,ho),coeff(n-2,g2) if n>=2 else 0)

def moments(word):
    n,T,A,B = 1,1,1,0
    for r in word:
        K,I,J,H,L,G = transfer(n,r)
        O = n*T-A
        T,A,B = K*T,I*A+J*O,H*A+L*O+G*(B-O)
        n += r
    return n,T,A,B

def word_for(macro,mask):
    return sum((macro[::-1] if mask>>i&1 else macro for i in range(9)),())

def match(word):
    n,T,A,B = moments(word)
    assert n==163
    x = F(A-T,162*T)
    variance = F(2*(n*T-A)-B,324*T)
    return (x-target_x)**2+(variance-target_var)**2,x,variance

@cache
def factors(a,r):
    n = a+r
    out = []
    for h in range(min(r,n//2)+1):
        o = comb(n-h-1,h-1) if h else 0
        out.append((comb(n-h,h)+o,o))
    return out

@cache
def moves(a,b,c,r):
    X,Y,Z = (factors(v,r) for v in (a,b,c))
    out = []
    for h,(cx,ox) in enumerate(X):
        for k in range(max(0,r-h-len(Z)+1),min(r-h,len(Y)-1)+1):
            cy,oy = Y[k]
            cz,oz = Z[r-h-k]
            det = ((cx-ox)*cy-cx*oy)*cz-cx*cy*oz
            assert det>=0
            if det:
                out.append(((a+r)//2-h,(b+r)//2-k,det))
    return out

def insert(P,N,r):
    d,e = divmod(N,2)
    D = (N+r)//2
    Q = [[0]*(D-i+1) for i in range(D+1)]
    for i,row in enumerate(P):
        for j,c in enumerate(row):
            if c:
                # A destination exists only after all three h's are feasible.
                for I,J,det in moves(2*i+1-e,2*j+e,2*(d-i-j)+e,r):
                    Q[I][J] += c*det
    return Q

def check_moments(P,N,word):
    d,e = divmod(N,2)
    n,T,A,B = moments(word)
    assert n==N+1
    assert sum(map(sum,P))==T
    assert sum((2*i+1-e)*sum(row) for i,row in enumerate(P))==A
    assert sum(4*(2*j+i-d)**2*c for i,row in enumerate(P) for j,c in enumerate(row))==B

for word in ((1,),(2,2),(1,3,2),(2,1,3),(3,2,1)):
    N,P = 0,[[1]]
    for r in word:
        P = insert(P,N,r)
        N += r
    check_moments(P,N,word)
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
        return d,0,True
    def at(k,b):
        n = p[-1]
        shift = 0
        for c in reversed(p[:-1]):
            shift += b
            n = (c<<shift)-k*n
        return (n>0)-(n<0)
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
        changes += prev<0
        if changes==d//2:
            return d,bits,True
    import sympy as S
    t = S.symbols('t')
    f = S.Poly.from_list(a[::-1],t,domain=S.ZZ)
    records = []
    for h,m in f.sqf_list()[1]:
        chain = h.sturm()
        def variation(neg):
            signs = [S.sign(q.LC())*(-1 if neg and q.degree()%2 else 1) for q in chain]
            return sum(u!=v for u,v in zip(signs,signs[1:]))
        records.append((h.degree(),m,variation(True),variation(False)))
    return sum(m*(u-v) for _,m,u,v in records),records,all(m==1 for _,m,_,_ in records)

for macro in macros:
    ranked = sorted((match(word_for(macro,mask)),mask) for mask in range(512))
    (score,x,var),mask = ranked[0]
    word = word_for(macro,mask)
    print("macro, selected mask (LSB first), floors at scale 10^6 of x,var,best/worst scores:",
          macro,mask,*((v*10**6).__floor__() for v in (x,var,score,ranked[-1][0][0])),flush=True)
    N,P = 0,[[1]]
    for r in word:
        P = insert(P,N,r)
        N += r
        moves.cache_clear()
    check_moments(P,N,word)
    P = insert(P,N,2)
    check_moments(P,N+2,word+(2,))
    nonzero = roots = simple_slices = 0
    methods = {}
    for i,a in enumerate(P):
        if not any(a):
            continue
        cnt,cert,simple = exact_slice(a)
        if cnt!=len(a)-1:
            print("ACTUAL SLICE FAILURE: ordered word, i, ascending coefficients, degree, "
                  "real count with multiplicity, square-free Sturm records",
                  word+(2,),i,a,len(a)-1,cnt,cert,flush=True)
            raise SystemExit
        methods[str(cert)] = methods.get(str(cert),0)+1
        nonzero += 1
        roots += cnt
        simple_slices += simple
    print("prefix followed by doubleton: N, nonzero full slices, certified roots, "
          "slices with all roots simple, sign-grid bits or fallback records:",
          N+2,nonzero,roots,simple_slices,methods,flush=True)
```
