```python
from pathlib import Path
from math import factorial
from collections import Counter
import subprocess, sys

w = Path("/tmp/chen_bessel_9dw_r846")
src = (w/"pairs.cpp").read_text()
mark = 'cout<<"row "<<n'
assert src.count(mark) == 1
(w/"audit.cpp").write_text(src.replace(mark, 'cout<<"counts "<<k<<" "<<u<<" "<<sum<<"\\n";\n        '+mark))
subprocess.run(["g++","-O3","-std=c++17",str(w/"audit.cpp"),"-lgmpxx","-lgmp","-o",str(w/"audit")], check=True)

def partitions(n, cap):
    if not n:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,)+rest

for n in range(4,11):
    ones, pairs = Counter(), Counter()
    for lam in partitions(n,n):
        hooks = 1
        for i,r in enumerate(lam):
            for j in range(r):
                hooks *= r-j+sum(s>j for s in lam[i+1:])
        wt = (factorial(n)//hooks)**2
        sites = [r-i for i,r in enumerate(lam) if r-i>=1]  # site label = x+1
        for k in sites:
            ones[k] += wt
            for l in sites:
                if l>k:
                    pairs[k,l] += wt
    text = subprocess.check_output([str(w/"audit"),str(n),"2",str(n-1)],text=True)
    for line in text.splitlines():
        tag,*v=line.split()
        if tag=="pair":
            k,l,c=map(int,v)
            assert c==pairs[k,l], (n,k,l)
        if tag=="counts":
            k,u,s=map(int,v)
            assert (u,s)==(ones[k],sum(pairs[k,l] for l in range(k+1,n+1)))
print("All emitted two-site counts and one-site counts agree with exact hook sums at n=4..10.", flush=True)

runner = r'''
from pathlib import Path
from math import comb
from fractions import Fraction
import sys, subprocess, time
sys.set_int_max_str_digits(20000)
w=Path(__file__).parent
n,a,b=map(int,sys.argv[1:])
t=time.monotonic()
text=subprocess.check_output([str(w/"audit"),*map(str,(n,a,b))],text=True,timeout=245)
def one(k):
    term=comb(2*n-1,n-k)
    total=term
    for m in range(n,k,-1):
        term,r=divmod(term*m*m*(m-k)*(m+k-1),(n-m+1)*(2*m-1)*(2*m-2))
        assert not r
        total=term-total
    return total
u={k:one(k) for k in range(a-1,b+2)}
margins=[]; errors=[]; ns=0; noncert=[]
for line in text.splitlines():
    tag,*v=line.split()
    if tag=="counts":
        k,c,s=map(int,v)
        assert k==a+len(margins) and c==u[k] and 0<=s<c
        gap=(c-s)**2-u[k-1]*u[k+1]
        margins.append((Fraction(gap,c*c),k))
        errors.append((Fraction(s,c),k))
        if gap<=0: noncert.append(k)
    elif tag=="row":
        nn,kk,nz,m,e,sgn=map(int,v)
        assert (nn,kk)==(n,k) and sgn==(gap>0)-(gap<0)
        assert (m,e)==(int(10**24*margins[-1][0]),int(10**24*errors[-1][0]))
        ns+=nz
assert len(margins)==b-a+1
(w/f"rows_{n}_{a}_{b}.txt").write_text(text)
def show(z):
    v,k=z
    return k,10**24*v.numerator//v.denominator
print("n, inclusive band, sites tested, nonzero pairs:",n,(a,b),len(margins),ns)
print("uncertified:",noncert,"minimum certified margin (k, floor times 10^24):",show(min(margins)))
print("maximum union correction/U (k, floor times 10^24):",show(max(errors)))
print("strict decreases, margin and correction:",*[sum(z[i][0]>z[i+1][0] for i in range(len(z)-1)) for z in [margins,errors]],"of",b-a)
print("seconds:",round(time.monotonic()-t,2),flush=True)
'''
(w/"run_band.py").write_text(runner)
for args in ((1024,64,124),(2048,91,117)):
    subprocess.run([sys.executable,str(w/"run_band.py"),*map(str,args)],check=True)
```
