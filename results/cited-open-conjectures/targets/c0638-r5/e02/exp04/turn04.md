```python
import math
import time
import pathlib
import tempfile
import subprocess
from scipy.integrate import solve_ivp
from scipy.special import airy

# Numerical reference only; the fixed-size gap certificates use integers.
def edge_reference(x0):
    q, v = airy(x0)[:2]
    u = v*v - x0*q*q
    def ode(x, y):
        q, v, u = y
        return v, x*q + 2*q**3, -q*q
    sol = solve_ivp(ode, (x0, 3), (q, v, u), method="DOP853",
                    rtol=6e-14, atol=1e-38)
    assert sol.success
    q, v, u = sol.y[:, -1]
    a, b = q*q/u, v/q
    kap = q*q + a*a + 2*a*b
    deriv = 2*q*v + 2*(a+b)*a*(2*b+a) + 2*a*(3+2*q*q-b*b)
    return kap, deriv

for x0 in (10, 12):
    print("reference start", x0, "kappa(3), kappa'(3):", edge_reference(x0), flush=True)

old = pathlib.Path("lis-block-xgau8znt").resolve()
if not (old/"block.cpp").is_file():
    print("Previous compiled-recurrence workspace unavailable.")
else:
    work = pathlib.Path(tempfile.mkdtemp(prefix="lis-six-", dir=".")).resolve()
    print("workspace", work, flush=True)
    # Allow a non-power-of-two coefficient block. Its transform is padded
    # to a power of two; only the next B coefficients carry into the next block.
    code = (old/"block.cpp").read_text()
    assert "int D=2*B,blocks" in code and code.count(".end(),c") == 3
    code = code.replace("int D=2*B,blocks=N/B+1,l=w+1;",
                        "int D=1; while(D<2*B) D*=2; int blocks=N/B+1,l=w+1;")
    code = code.replace("a.end(),ca", "a.begin()+2*B,ca")
    code = code.replace("b.end(),cb", "b.begin()+2*B,cb")
    code = code.replace("a.end(),cf", "a.begin()+2*B,cf")
    (work/"six.cpp").write_text(code)
    subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(work/"six.cpp"),"-o",str(work/"six.so")], check=True)

    driver = r'''
import ctypes, math, os, time, sys
from array import array
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal, localcontext
from pathlib import Path
from sympy import isprime

work=Path(__file__).resolve().parent
fn=ctypes.CDLL(str(work/"six.so")).counts
fn.argtypes=[ctypes.c_int]*3+[ctypes.c_uint32,ctypes.POINTER(ctypes.c_uint32)]
fn.restype=None
m=6
N=m**6
rows=[N-1,N]
ks=[math.isqrt(4*n)+3*m for n in rows]
widths=list(range(ks[0]-2,ks[1]+2))
bound=math.factorial(N)

def calc(w,B,p):
    out=(ctypes.c_uint32*2)()
    fn(N,w,B,p,out)
    return tuple(out)

def run(seconds=249):
    start=time.monotonic()
    config=work/"blocksize"
    if not config.exists():
        p=(2**28-1)//1024*1024+1
        while not isprime(p): p-=1024
        timings={}
        expected=None
        for B in (256,min(widths)+1):
            t=time.perf_counter()
            for w in widths:
                r=calc(w,B,p)
                if B==256:
                    if expected is None: expected={}
                    expected[w]=r
                else: assert r==expected[w]
            timings[B]=time.perf_counter()-t
        config.write_text(str(min(timings,key=timings.get)))
        print("all five width residues agree under two blockings; timings",timings,flush=True)
    B=int(config.read_text())
    D=1<<(2*B-1).bit_length()
    cap=min(2**30-1,math.isqrt((2**64-1)//(N//B+1)))
    p=(cap-1)//D*D+1
    M=1; primes=[]
    while M<=bound:
        while not isprime(p): p-=D
        assert p>N+max(widths) and (N//B+1)*(p-1)**2<2**64
        primes.append(p); M*=p; p-=D
    while not isprime(p): p-=D
    check=p
    print("block",B,"required primes per width",len(primes),"CRT bits",M.bit_length(),
          "bound bits",bound.bit_length(),flush=True)
    threads=min(2,len(os.sched_getaffinity(0))) if hasattr(os,"sched_getaffinity") else 1
    with ThreadPoolExecutor(max_workers=threads) as pool:
        for w in widths:
            path=work/("w%d.u32"%w)
            pos=path.stat().st_size//8 if path.exists() else 0
            assert not path.exists() or path.stat().st_size==pos*8
            with path.open("ab") as f:
                while pos<len(primes):
                    batch=primes[pos:pos+64]
                    buf=array("I")
                    assert buf.itemsize==4
                    for r in pool.map(lambda p:calc(w,B,p),batch):
                        buf.extend(r)
                    buf.tofile(f); f.flush(); pos+=len(batch)
                    if time.monotonic()-start>=seconds:
                        print("checkpoint width",w,"primes",pos,"of",len(primes),
                              "seconds",round(time.monotonic()-start,1),flush=True)
                        return
            print("finished residues width",w,"seconds",round(time.monotonic()-start,1),flush=True)
    # Balanced CRT for the two cumulative counts at each width.
    def merge(values):
        level=[(p,a,b) for p,(a,b) in zip(primes,values)]
        while len(level)>1:
            nxt=[]
            for j in range(0,len(level)-1,2):
                P,a,b=level[j]; Q,c,d=level[j+1]
                v=pow(P,-1,Q)
                nxt.append((P*Q,a+P*((c-a)*v%Q),b+P*((d-b)*v%Q)))
            if len(level)%2: nxt.append(level[-1])
            level=nxt
        assert level[0][0]==M
        return level[0][1:]
    # The same CRT inverses serve all widths. An incremental reconstruction
    # avoids repeated large modular inverses at the top of a product tree.
    vals=[]
    for w in widths:
        buf=array("I")
        with (work/("w%d.u32"%w)).open("rb") as f: buf.fromfile(f,2*len(primes))
        vals.append(buf)
    X=[[0,0] for w in widths]; product=1
    for j,p in enumerate(primes):
        v=pow(product,-1,p)
        for t,buf in enumerate(vals):
            for i in (0,1):
                a=X[t][i]
                X[t][i]=a+product*(((buf[2*j+i]-a)*v)%p)
        product*=p
    assert product==M and M>bound
    for w,pair in zip(widths,X):
        assert tuple(a%check for a in pair)==calc(w,B,check)
        assert all(0<=a<=math.factorial(n) for a,n in zip(pair,rows))
    for i,(n,k) in enumerate(zip(rows,ks)):
        A=[X[widths.index(w)][i] for w in range(k-2,k+2)]
        L,Z,H=[b-a for a,b in zip(A,A[1:])]
        assert min(L,Z,H)>0
        den=L*H; gap=Z*Z-den
        with localcontext() as c:
            c.prec=40
            scaled=m*m*(Decimal(Z*Z)/Decimal(den)).ln()
        print("n,k",n,k,"sign(D)",(gap>0)-(gap<0),"bits(abs(D))",abs(gap).bit_length(),
              "D mod 10^18",gap%10**18,"floor(10^20 R)",10**20*Z*Z//den,
              "m^2 C",scaled,flush=True)
if __name__=="__main__": run()
'''
    (work/"driver.py").write_text(driver)
    subprocess.run([__import__("sys").executable, str(work/"driver.py")], check=True)
```
