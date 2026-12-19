```python
from pathlib import Path
import sys, pickle
root = Path("/tmp/lis_tw_u5xddqoa")
sys.path.insert(0, str(root))
(root / "discs.py").write_text(r'''
from fractions import Fraction as F
from seed import S as SS, up

B = 512
S = 1 << B
def initial(ix, state):
    q,p,eq,ep = state
    l,r = F(q-eq,SS), F(q+eq,SS)
    b,d = F(p-ep,SS), F(p+ep,SS)
    assert l>0 and d<0
    x = F(ix,8)
    a,A = l*l,r*r
    u = d*d-min(x*a,x*A) if False else d*d-max(x*a,x*A)-A*A
    U = b*b-min(x*a,x*A)-a*a
    assert u>0
    boxes = [(a,A),(b/l,d/r),(a/U,A/u)]
    mid,err = [],0
    for lo,hi in boxes:
        m = int((lo+hi)*S//2)
        e = max(m-lo*S,hi*S-m)
        mid.append(m)
        err = max(err,up(e.numerator,e.denominator))
    return mid,err

def tail(a,b,n):
    # Nonnegative arrays; sum all products with i+j >= n.
    suff = [0]*(len(b)+1)
    for i in range(len(b)-1,-1,-1):
        suff[i] = suff[i+1]+b[i]
    return sum(v*suff[max(0,min(len(b),n-i))] for i,v in enumerate(a))

def cv(a,b,i,j0=0):
    return sum(a[j]*b[i-j] for j in range(j0,i+1))

def base(ix,state,N):
    # t=2(s-ix/8); A=q^2, y=q'/q, g=q^2/u, u=(q')^2-s*q^2-q^4.
    (a,b,c),e0 = initial(ix,state)
    A,y,g = [a],[b],[c]
    w = []
    for i in range(N+1):
        yg = 2*cv(y,g,i)+cv(g,g,i)
        w.append(A[i]+yg//S)
        if i==N: break
        x = ix*(S//8) if i==0 else S//2 if i==1 else 0
        A.append(cv(A,y,i)//((i+1)*S))
        y.append(((x+2*A[i])*S-cv(y,y,i))//(2*(i+1)*S))
        g.append(yg//(2*(i+1)*S))
    aa,bb,cc = [list(map(abs,v)) for v in (A,y,g)]
    na,nb,nc = [up(sum(v),S) for v in (aa,bb,cc)]
    K = max(na+nb+2, nb+2, nb+2*nc+3)
    # ODE residual on |t|<=1, scaled by S. Low coefficients have
    # per-coefficient error <=i+1; high ones are bounded in l1.
    res = N*(N+1)//2 + max(up(tail(aa,bb,N),S),
          aa[N]+up(tail(bb,bb,N),2*S),
          up(2*tail(bb,cc,N)+tail(cc,cc,N),2*S))
    E = (e0+res) << up(3*K,2)
    if E>=S: raise ArithmeticError(("ODE bootstrap",ix,N,E.bit_length()-B))
    # Gronwall, along every complex radius, now gives error <= E/S.
    ew = E*(4+2*nb+4*nc)+N+1+up(2*tail(bb,cc,N+1)+tail(cc,cc,N+1),S)
    return w,ew

def weights(N,a,d):
    return [up(S*pow(a,j),pow(d,j)) for j in range(N+1)]
def weighted(v,ws):
    return [up(abs(x)*y,S) for x,y in zip(v,ws)]

def verify(ix,state,N=180,H=24,verbose=False):
    p,e = base(ix,state,N)
    bounds=[]
    for h in range(H+1):
        n = len(p)-1
        ws = weights(n,48-h,48)
        a = weighted(p,ws)
        spread = sum(a[1:])
        mP = p[0]-spread
        m,M = mP-e,p[0]+spread+e
        if verbose and (h%4==0 or m<=0):
            print("  h",h,"w-center floor*1e6",p[0]*10**6//S,
                  "spread ceil*1e6",up(spread*10**6,S),
                  "error < 2^",e.bit_length()-B,flush=True)
        if m<=0: raise ArithmeticError(("disc",ix,h,m.bit_length()-B))
        bounds.append((m,M))
        if h==H: break
        # T approximates p'/p in t. Exact low-order residual from long
        # division is < p[0] per coefficient in units S^-2.
        T = []
        for i in range(n):
            T.append(((i+1)*p[i+1]*S-cv(p,T,i,1))//p[0])
        b = weighted(T,ws)
        res = up(n*p[0]+tail(a,b,n),S)
        et = up(res*S,mP)
        # Compare (log w)'' to (log p)'' by Cauchy on the next disk;
        # compare (log p)'' to T' similarly. Both derivatives are in t.
        lost = a[-1]+a[-2]
        e += up(2*(2*48**2*up(e*S,m)+48*et),1<<h)+lost+n
        p = [p[i]-(2*(i+1)*T[i+1]//(1<<h)) for i in range(n-1)]
    m,M = map(lambda z:F(z,S),bounds[-1])
    Q = (M+m/2)/(m/2)
    # Shrink disks to radius 1/16 in s, in widths delta0*(4/5)^j.
    delta0=(F(48-H,96)-F(1,16))/5
    change=(2*Q+Q*Q)/delta0**2*F(32,7*(1<<(H+1)))
    return bounds,change/(m/2)
''')
from discs import verify, S
with (root/"centers.pkl").open("rb") as f:
    data=pickle.load(f)
for ix in [-64,-32,0,32,64]:
    print("center",ix,"/8",flush=True)
    try:
        bb,t=verify(ix,data[ix],verbose=True)
        print("all-depth budget fraction ceil*1e6",
              -(-(t*10**6).numerator//(t*10**6).denominator),flush=True)
    except ArithmeticError as exc:
        print("NOT certified:",exc,flush=True)
```
