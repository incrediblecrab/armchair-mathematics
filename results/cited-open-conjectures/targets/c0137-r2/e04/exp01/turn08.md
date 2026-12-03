```python
from math import gcd
from functools import lru_cache
from collections import Counter
import sympy as sp

# If f is the monic lift and mu=log M(f), then for every K>=1,
# v2 Res(f,x^K-1) <= 2d + K*mu/log(2) < 2d + 101*K/1000.
# Nonvanishing follows from the root-of-unity exclusions. A local block
# with odd residual order m and ramification e contributes at least
# its lift degree times g(s,e) whenever m|K and 2^s||K. Starting at
# v2(alpha^(K/2^s)-1)>=1/e, squaring sends v to at least min(2v,1+v).
# This test uses no floating-point arithmetic or irreducibility heuristics.
assert 6934*1000 < 101*69314   # mu < .06934; log(2) > .69314

@lru_cache(None)
def orbit(m):
    r, z = 1, 2 % m
    while z not in (1,m-1):
        r += 1
        z = 2*z % m
    return r, int(sp.totient(m))//(2*r)

def blocks(p, hi):
    A, B = ((v & -v) for v in (p-1,p+1))
    e1 = (A+B-2)//2
    # (odd order m, lift ramification e, trace block degree b, copies).
    # At residual x=1 the trace lift doubles the ramification bound.
    out = [(1,2*e1,e1,1)] if e1<=hi else []
    for k,e in ((p-1,A),(p+1,B)):
        for m in sp.divisors(k//e):
            if m<=3:
                continue
            r,num = orbit(m)
            if r*e<=hi:
                out.append((m,e,r*e,num))
    return sorted(out, key=lambda a:-a[2])

# Safe rational upper bounds on logs, using a tabulated upper Riemann
# approximation of log(x) for the residual mantissa. Fixed-point scale 10^6.
from fractions import Fraction as Q
def logup(x):
    x=Q(x)
    j=x.numerator.bit_length()-x.denominator.bit_length()
    if (1<<j)>x:
        j-=1
    z=(x/(1<<j)-1)/(x/(1<<j)+1)
    h=2*sum(z**(2*i+1)/(2*i+1) for i in range(5))+2*z**11/(11*(1-z*z))
    return j*Q(693148,10**6)+h

def window(p):
    L=logup(8*p)
    lo=int(p*Q(693147,10**6)/(8*logup(Q(p,5))))+1
    hi=int(Q(25,9)*L*(L+Q(3,10)))
    return lo+(lo%2),hi-(hi%2)

def test(p):
    lo,hi=window(p)
    bs=blocks(p,hi)
    n=len(bs)
    cut=(1<<(hi+1))-1
    tail=[1]*(n+1)
    for i in reversed(range(n)):
        b,num=bs[i][2:]
        w=tail[i+1]
        for j in range(min(num,hi//b)):
            w=(w|(w<<b))&cut
        tail[i]=w
    if not tail[0]>>lo:
        return "old", None

    # Only small odd multipliers can matter. Every order or pairwise lcm
    # is a valid test; omitting other multipliers can only miss exclusions.
    orders={1}|{a[0] for a in bs}
    odds=orders|{m*n//gcd(m,n) for m in orders for n in orders}
    rows=set()
    for k in odds:
        K=k
        while K<=64*hi:
            entries=[]
            for m,e,b,num in bs:
                if k%m:
                    entries.append(0)
                    continue
                R=K//k
                if R<=e:
                    assert 2*b*R % e == 0
                    entries.append(2*b*R//e)
                else:
                    entries.append(2*b*(R.bit_length()-e.bit_length()+1))
            # Even in the most favorable possible profile, an inequality
            # with sum_i (v_i-2b_i)*copies_i <= .101K does not cut.
            row=tuple(v-2*a[2] for v,a in zip(entries,bs))
            if 1000*sum(max(0,z)*a[3] for z,a in zip(row,bs))>101*K:
                rows.add((row,(101*K)//1000))
            K*=2
    if not rows:
        return "survives",None
    rows=sorted(rows,key=lambda a:a[1])

    # Exhaust all locally possible profiles unless one already survives.
    # A search budget may label a case inconclusive but cannot exclude it.
    selected=[0]*n
    nodes=0
    def dfs(i,d):
        nonlocal nodes
        nodes+=1
        if nodes>35000:
            return "budget"
        high=hi-d
        low=max(0,lo-d)
        if high<0 or ((tail[i]>>low)&((1<<(high-low+1))-1))==0:
            return None
        if i==n:
            if all(sum(z*j for z,j in zip(row,selected))<=limit
                   for row,limit in rows):
                return ("survives",d)
            return None
        b,num=bs[i][2:]
        for j in range(min(high//b,num)+1):
            selected[i]=j
            ans=dfs(i+1,d+j*b)
            if ans is not None:
                return ans
        return None
    ans=dfs(0,0)
    if ans is None:
        return "new", (lo,hi,bs,len(rows),nodes)
    if ans=="budget":
        return ans,None
    return "survives",ans[1]

import time
start=time.monotonic()
counts=Counter()
new=[]
last=None
for p in sp.primerange(1601,50000):
    if time.monotonic()-start>265:
        break
    last=p
    status,detail=test(p)
    counts[status]+=1
    if status=="new":
        new.append(p)
        if len(new)<=5:
            print("new exclusion",p,"window, blocks, rows, visited:",detail,flush=True)
    if sum(counts.values())%600==0:
        print("progress",p,dict(counts),flush=True)
print("last prime",last,"statuses:",dict(counts))
print("first and last new exclusions:",new[:24],new[-12:])
```
