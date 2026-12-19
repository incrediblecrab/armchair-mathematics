```python
from functools import cache
from math import comb, factorial, gcd
from fractions import Fraction
from decimal import Decimal, localcontext

one, zero = (1, 0, 0, 0), (0, 0, 0, 0)

def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return a*e, a*f+b*e, a*g+b*f+c*e, a*h+b*g+c*f+d*e

def det(A):
    A = [list(row) for row in A]
    scale = 1
    for _ in range(2):
        for i,row in enumerate(A):
            g = gcd(*(x for entry in row for x in entry))
            assert g > 0
            scale *= g
            A[i] = [tuple(x//g for x in entry) for entry in row]
        A = list(map(list, zip(*A)))
    prev = one
    for k in range(len(A)-1):
        pivot = A[k][k]
        assert pivot[0] != 0
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                x = mul(pivot, A[i][j])
                y = mul(A[i][k], A[k][j])
                q = []
                for d in range(4):
                    num = x[d]-y[d]-sum(prev[h]*q[d-h] for h in range(1,d+1))
                    u, r = divmod(num, prev[0])
                    assert r == 0
                    q.append(u)
                A[i][j] = tuple(q)
        prev = pivot
    return tuple(scale*x for x in A[-1][-1])

@cache
def f(n):
    a,b,c,d = one
    for h in range(1,n+1):
        z = n+1-h
        a,b,c,d = z*a, z*b+h*a, z*c+h*b, z*d+h*c
    return a,b,c,d

# A(z,t) = 1/g'_{t,1}(z) = (1-t) exp(z)/(1-t exp((1-t)z)).
# Q is the production matrix with zeroth row and column removed.
@cache
def atom(n):
    out = [0]*4
    for q in range(4):
        for h in range(min(n,3-q)+1):
            v = comb(n,h)*(-q)**h*(q+1)**(n-h)
            out[q+h] += v
            if q+h < 3:
                out[q+h+1] -= v
    return tuple(out)

def entry(u,v):
    if v > u+1:
        return zero
    scale = comb(u+1,v)
    return tuple(scale*x for x in atom(u+1-v))

cases = []
for m in range(2,9):
    for L in (6,7,11):
        V = tuple(h*L+e for h in range(m) for e in (0,1))
        I = tuple(v+3 for v in V)
        for s in (0,1,m*L):
            for g, offsets in enumerate((V, range(2*m))):
                p = tuple(s+v for v in offsets)
                cases.append(((m,L,s,g),V,I,p))

M = max(max(V) for _,V,_,_ in cases)
P = max(max(p) for _,_,_,p in cases)
Q = [[entry(u,v) for v in range(u+2)] for u in range(M+P)]
col = [one]+[zero]*(M+P)
right = [col[:M+1]]
for d in range(1,P+1):
    nxt = []
    for u in range(M+P-d+1):
        a=b=c=e=0
        for v,(i,j,k,l) in enumerate(Q[u]):
            w,x,y,z = col[v]
            a += i*w
            b += i*x+j*w
            c += i*y+j*x+k*w
            e += i*z+j*y+k*x+l*w
        nxt.append((a,b,c,e))
    col = nxt
    assert col[0] == f(d)
    assert all(col[u][0] == factorial(d)*d**u for u in range(M+1))
    right.append(col[:M+1])

@cache
def middle(V):
    I = tuple(v+3 for v in V)
    B = det([[entry(i,v) for v in V] for i in I])
    expect = one
    for v in V[::2]:
        expect = mul(expect,(1,-2,35,36))
    assert B[0] > 0 and B == tuple(B[0]*x for x in expect)
    return B

def sci(q):
    with localcontext() as ctx:
        ctx.prec = 8
        return str(Decimal(q.numerator)/Decimal(q.denominator))

records = [[],[]]
for key,V,I,p in cases:
    m,L,s,g = key
    J = tuple(j+1 for j in p)
    # H[I,J] = (O(Q) Q R)[I,J-1],  R[v,d]=(Q**d)[v,0].
    # Select I and V at the two interfaces. det O(Q)[I,I] = 1.
    B = middle(V)
    S = det([[right[d][v] for d in p] for v in V])
    sel = mul(B,S)
    full = det([[f(i+j) for j in J] for i in I])
    rest = full[3]-sel[3]
    records[g].append((key,sel[3],rest,Fraction(sel[3],full[3])))
    if key == (2,6,0,0):
        assert full[3] == 2011691919818079899124373106196480000
        print("starter: middle block jet, right factor jet:",B,S)
        print("starter: four terms B[h]*S[3-h]:",
              [B[h]*S[3-h] for h in range(4)])
        print("starter: selected cubic, all other summands combined, full:",
              sel[3],rest,full[3],flush=True)

for g,rec in enumerate(records):
    print("column type",("separated","consecutive")[g],"cases",len(rec))
    for k,label in ((1,"selected cubic"),(2,"remainder cubic")):
        print(label,"(-,0,+)", tuple(sum(((v[k]>0)-(v[k]<0))==j for v in rec)
                                         for j in (-1,0,1)))
    for fun in (min,max):
        key,_,_,ratio = fun(rec,key=lambda x:x[3])
        print(fun.__name__,"selected/full cubic:",key,sci(ratio))
```
