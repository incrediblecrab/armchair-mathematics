```python
from math import comb, isqrt
from time import monotonic

# Complete the finite field-size gaps below the previously certified
# all-real-q tails. These are inclusive tail thresholds, starting at rank 5.
K = dict(enumerate((2,2,10,23,43,70,105,149,204,271,344,437,540,656,
                    778,941,1136,1292,1561,1648,1977,2113,2360,2875,
                    3189,3174,3673,3906,5331,4642,5388,5828,5827,9253,
                    7555,11121),5))
limit=max(K.values())-1
prime=bytearray(b"\1")*(limit+1)
prime[:2]=b"\0\0"
for p in range(2,isqrt(limit)+1):
    if prime[p]:
        prime[p*p::p]=b"\0"*len(prime[p*p::p])
fields=set()
for p in range(2,limit+1):
    if prime[p]:
        a=p
        while a<=limit:
            fields.add(a); a*=p
fields=sorted(fields)
B=1<<34

def gammas(r,q):
    pw=[q**j for j in range(r+1)]
    mob=[q**comb(j,2) for j in range(r+1)]
    gb=[1]; H=[(1,)]; G=[(1,)]
    for n in range(1,r+1):
        gb=[1]+[gb[k-1]+pw[k]*gb[k] for k in range(1,n)]+[1]
        diff=[0]*(n+1)
        for k in range(n-1):
            c=gb[k]*mob[n-k]
            for i,a in enumerate(H[k]):
                y=c*a
                diff[i+1]+=y
                diff[i+n-k]-=y
        h=[]; a=0
        for b in diff[:-1]:
            a+=b; h.append(a)
        h[0]+=mob[n]
        H.append(h)
        g=[]
        for i in range((n-1)//2+1):
            g.append(h[i]-sum(b*comb(n-1-2*j,i-j) for j,b in enumerate(g)))
        G.append(g)
    return G

def prepare(a,q):
    d=len(a)-1
    return tuple((v*(-q)**i)<<(34*(d-i)) for i,v in reversed(list(enumerate(a))))

def ev(p,y):
    z=p[0]
    for v in p[1:]: z=z*y+v
    return z

def dividers(r,q,G):
    result={}; prev=[]
    for n in range(1,r+1):
        d=(n-1)//2
        if n>=5: result[n]=prev[:d-1]
        if not d: continue
        p=prepare(G[n],q)
        div=prev[:d-1]
        assert all((-1)**j*ev(p,y)>0 for j,y in enumerate(div,1)),(q,n)
        hi=2*div[-1] if div else B
        while (-1)**d*ev(p,hi)<=0: hi=2*hi+1
        bounds=[0]+div+[hi]
        prev=[]
        for i,(l,h) in enumerate(zip(bounds,bounds[1:])):
            s=(-1)**i
            while h-l>1:
                m=(l+h)//2; u=s*ev(p,m)
                if u>0: l=m
                elif u<0: h=m
                else:
                    l=h=m; break
            prev.append((l+h)//2)
    return result

def certify(r,q,G,ys):
    N=q*(q+1); D=(q-1)**(r-3)
    sigs=([(q*(q-k),N*(k==0),N*(k<=1),0,0) for k in (0,1,2,q)]
          +[(q*q,N,N,-1,2),(q*q-1,q*q-1,N,0,1)]
          +[(q*q-k,q-1+q*(q-k),N-1,0,1-k) for k in (2,q)])
    d=(r-1)//2
    assert len(ys)==d-1 and ys==sorted(set(ys)) and ys[0]>0
    for m,e,b,c,k in sigs:
        a=G[r][:]
        for v,l,h in ((G[r-1],-q-1-D*m,0),(G[r-2],1+D*e,-1-D*b),
                      (G[r-3],D*c,D*k)):
            for i,w in enumerate(v):
                a[i]+=l*w
                if h: a[i+1]+=h*w
        if min(a[0],a[-1])<=0: return False
        p=prepare(a,q)
        if any((-1)**j*ev(p,y)<=0 for j,y in enumerate(ys,1)): return False
    return True

start=monotonic(); anchor=0; seps={}; anchors=0
tests=0; failures=[]; counts={r:0 for r in K}; done=0
for q in fields:
    rr=[r for r,k in K.items() if q<k]
    G=gammas(max(rr),q)
    refreshed=False
    if not anchor or q>anchor+max(1,anchor//16):
        anchor=q; anchors+=1; seps=dividers(max(rr),q,G); refreshed=True
    for r in rr:
        if not certify(r,q,G,seps[r]):
            if not refreshed:
                anchor=q; anchors+=1; seps=dividers(max(rr),q,G); refreshed=True
            if not certify(r,q,G,seps[r]):
                failures.append((r,q))
                continue
        counts[r]+=1; tests+=1
    done+=1
    if done%250==0 or done==len(fields) or monotonic()-start>235:
        print("fields",done,"/",len(fields),"last q",q,"verified hulls",tests,
              "anchors",anchors,"unresolved",failures,"secs",round(monotonic()-start,1),
              flush=True)
    if monotonic()-start>235: break
print("finite-gap verified/required by rank",
      [(r,n,sum(q<k for q in fields)) for (r,k),n in zip(K.items(),counts.values())])
```
