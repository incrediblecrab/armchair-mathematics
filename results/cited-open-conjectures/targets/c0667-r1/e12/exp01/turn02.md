```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="limb-schur-"))
print("WORK", work, flush=True)
src = r'''
from functools import lru_cache
from math import isqrt
from collections import Counter
import sys, json
from pathlib import Path

Q = 1 << 32
L = dict(zip(range(61,76), (4393828086496,1464609362165,488203120721,162734373573,54244791190,18071626956,95877598841340315,30319158892655616,9587759884134031,3031915889265561,958775988413402,303191588926555,95877598841339,30319158892655,9391216425064)))
def ceildiv(a,b): return -(-a//b)
def sqrtup(a): return isqrt(a-1)+1 if a else 0
def threshold(n): return L[n]+3, 1 << (104 if n<=66 else 128)

@lru_cache(None)
def broom(k,d):
    # Hub, k leaves, d-edge handle. Return clipped radius endpoints in Q units.
    # At x>=2 the eliminated leaves and handle have radius strictly below x.
    def above(a):
        u,v=0,1
        for _ in range(d):
            u,v=v,a*v-Q*Q*u
        return (a*a-k*Q*Q)*v < a*Q*Q*u
    lo,hi=2*Q,9*Q
    if not above(lo): return lo,lo
    while hi-lo>1:
        mid=(hi+lo)//2
        if above(mid): lo=mid
        else: hi=mid
    return lo,hi

@lru_cache(None)
def Mbound(d,t):
    return min((t+max(d-1,0))*Q, 2*Q+sqrtup((t*t+4)*Q*Q))

@lru_cache(None)
def relupper(d,m,j):
    # Relocate the parent edge of all but j of the t non-neighbors to p.
    # Distances on the specified path do not change; the original Perron
    # vector witnesses a nondecreasing Rayleigh quotient even for nested moves.
    D=m-j+int(d>0)
    M=Mbound(d,j)
    c=j+int(d>=2)
    s=ceildiv(D*Q+M+sqrtup((D*Q-M)**2+4*c*Q*Q),2)
    hi=sqrtup(s*Q)
    if j:
        hi=min(hi,relupper(d,m,j-1))
    else:
        hi=min(hi,broom(m,d)[1])
    return hi

@lru_cache(None)
def transfer(R):
    # Upper integer bounds on Q*S_d(R/Q) via nonnegative differences.
    a=b=Q
    out=[a]
    for _ in range(75):
        b+=ceildiv((R-2*Q)*a,Q)
        a+=b
        out.append(a)
    return out

@lru_cache(350000)
def inv(h,d,t,lo,hi,second=True):
    D=h-d-1-t+int(d>0)
    hub=min(h*Q,ceildiv(2*((h-1)*Q-lo)*Q*Q,lo*(lo-Q)))
    s0,s1=lo*lo//Q,ceildiv(hi*hi,Q)
    M=Mbound(d,t)
    if s0>M:
        cmax=t+int(d>=2)
        cmin=int(t>0 or d>=2)
        Y=ceildiv(cmax*Q**3,(s0-M)**2)
        if second:
            # Positive term rounded up; magnitude of subtracted term rounded down.
            Y2=ceildiv(Q*(2*s0-M)*(s1-D*Q),s0*(s0-M))-cmin*Q**3//(s1*(s1-M))
            Y=min(Y,Y2)
        if Y<0: return 0  # interval inconsistent with this bucket
        hub=min(hub,2*(Q+Y))
    return hub*transfer(hi)[d]**2

@lru_cache(None)
def limbs(h):
    rows=[]
    for d in range(h):
        m=h-d-1
        for t in range(m+1):
            D=m-t+int(d>0)
            if D<3: continue  # r>2, and r<=deg at a Perron maximum
            c=t+int(d>=2)
            hi=min(relupper(d,m,t),D*Q,sqrtup((D+c)*Q*Q))
            lo=max(broom(m-t,d)[0],isqrt(D*Q*Q))
            if hi<=2*Q or hi<lo: continue
            w=inv(h,d,t,lo,hi)
            if w: rows.append((w,d,t,lo,hi))
    return sorted(rows,reverse=True)

def run(n):
    A,B=threshold(n)
    assert A*Q<B
    cutoff=Q**6*B**2//A**2
    cnt=Counter()
    survivors=[]
    for h in range(6,n//2+1):
        H=n-h
        left,right=limbs(h),limbs(H)
        for i,(w,d,t,lo,hi) in enumerate(left):
            for j in range(i if h==H else 0,len(right)):
                W,e,u,Lo,Hi=right[j]
                if w*W<=cutoff: break
                if lo>Hi+1 or Lo>hi+1: continue
                cnt['overlap_after_local']+=1
                x=inv(h,d,t,max(lo,Lo-1),min(hi,Hi+1))
                y=inv(H,e,u,max(Lo,lo-1),min(Hi,hi+1))
                if x*y<=cutoff: continue
                survivors.append((h,d,t,H,e,u))
                cnt['positive' if t+u else 'brooms']+=1
    dest=Path(__file__).with_name('surv-%d.json'%n)
    dest.write_text(json.dumps(survivors))
    pos=[z for z in survivors if z[2]+z[5]]
    print(n,dict(cnt),'defect_hist',sorted(Counter(z[2]+z[5] for z in pos).items()),'sample',pos[:3],flush=True)

if __name__=='__main__':
    for n in map(int,sys.argv[1:]): run(n)
'''
script = work / "screen.py"
script.write_text(src)
import subprocess, sys
subprocess.run([sys.executable, str(script), *map(str,range(61,76))], check=True)
```
