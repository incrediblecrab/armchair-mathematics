```python
from functools import lru_cache

# Count dyadic layer profiles of E. This is a relaxation of the Boolean
# model: every rejection below uses necessary conditions, not a SAT timeout.
M = 512
n = [256 >> a for a in range(9)]
def cd(x,y): return -((-x)//y)

# Exact common-mask caps on groups of orders 32 and 64 at weight >5m/8.
# If an odd step exists, dilate it to 1, translate an omission to 0,
# and enumerate all omission gaps (1,2,3). Otherwise halve the group.
caps = {1:0,2:0,4:0,8:0,16:0}
def smallcap(m):
    p = 5*m//8+1
    c = m-p
    allbits = (1<<m)-1
    def rot(x,k):
        return ((x<<k)&allbits) | (x>>(m-k))
    best = caps[m//2]
    leaves = 0
    def visit(i,pos,rem,holes):
        nonlocal best,leaves
        if i==c:
            assert pos==m and rem==0
            j = allbits^holes
            count = 2*sum(not(j&rot(j,k)&rot(j,2*k))
                          for k in range(1,m//2))
            best=max(best,count)
            leaves+=1
            return
        for loss in range(0,min(2,rem)+1):
            if rem-loss<=2*(c-i-1):
                visit(i+1,pos+3-loss,rem-loss,holes|(1<<pos))
    visit(0,0,3*c-m,0)
    print("order",m,"weight",p,"gap lists",leaves,"max signed",best,flush=True)
    return best
for m in (32,64):
    caps[m]=smallcap(m)
caps.update({128:14,256:46,512:256})  # reported smaller-group certificates

@lru_cache(None)
def allowed(m,p,b):
    # Test whether at least b signed forced steps in a subgroup of order m
    # are compatible with a common weight-p mask on a coset of that group.
    # Test exactly b, with b even: thinning the signed step set is valid.
    if b==0: return True
    D=2*m-3*p
    if b>caps[m] or D<0: return False
    options=[]
    h=1
    while h<m:
        # S={0} union 3K. Bound |S+H| for the order-h subgroup.
        cos=max(cd(b+1,h),1+cd(max(0,b-caps[h]),h))
        # If at least one unit step is forced, its two signs occupy
        # distinct nonzero cosets unless m/h=2.
        if b>caps[m//2] and m//h>=4: cos=max(cos,3)
        options.append((h,(cos-1)*h))
        h*=2
    total=0
    for r in range(m):
        size=1 if r==0 else min([m]+[h+r*g for h,g in options])
        # Kneser with the actual stabilizer of rS gives this lower bound.
        if r*D<cd(p,2) and size+b>m: return False
        # At most two signed steps map to any doubled step.
        if r*D<2*p-m and size+cd(b,2)>m: return False
        total+=m-size
        if size==m: return p*(m-p)<=D*total
        if r and size==min([m]+[h+(r+1)*g for h,g in options]):
            # Growth lower bound may stagnate; use no average-distance cut.
            if any(g==0 and h==size for h,g in options): return True
    return True

@lru_cache(None)
def ub(m,p):
    # allowed(b) is monotone as a necessary test (each bound tightens).
    lo,hi=0,caps[m]//2+1
    while hi-lo>1:
        z=(hi+lo)//2
        if allowed(m,p,2*z): lo=z
        else: hi=z
    return 2*lo

def solve(o):
    e=641-o
    counts=[0,0,0]
    ranges=[set() for _ in range(5)]
    def walk(a,tail):
        # tail = E layer sizes strictly below the current layer in order.
        if a<0:
            q=tail
            s=[sum(q[i:]) for i in range(10)]
            if s[0]!=e: return
            counts[0]+=1
            # Lower bounds per layer on signed forced steps. ± signs are
            # distinct: the unique involution cannot be forced.
            k=[2*cd(max(0,q[i]+2*(q[i+1] if i<8 else 0)-n[i]),2)
               for i in range(9)]
            if any(k[i]>n[i]-q[i] for i in range(9)): return
            # Triple (odd x,2x,3x) in each even subgroup, using the
            # tripling-overlap improvement whenever its even child has
            # a forced step (hence acts on the odd-index mask there).
            for i in range(8):
                x=max(0,cd(5*q[i]-3*n[i],3)) if sum(k[i+1:]) else 0
                if s[i+2]<s[i]-n[i]+cd(x,2): return
            counts[1]+=1
            cc=[]
            for i in range(9):
                m=512>>i
                # A forced step in 2^i G acts separately on every coset
                # in J and in E. Take a heaviest coset, also within any
                # known valuation layer of E above this subgroup.
                p=max([cd(o,1<<i),s[i]]+
                      [cd(q[t],1<<(i-t-1)) for t in range(i)])
                cap=ub(m,p)
                cc.append(cap)
                if sum(k[i:])>cap:return
            counts[2]+=1
            for z,t in zip(ranges,(s[1],q[0],sum(k),sum(k[1:]),
                                    max(k[0],sum(k)-cc[1]))):
                z.add(t)
            return
        below=sum(tail)
        ceiling=(5*(512>>a))//8
        lo,hi=0,min(n[a],ceiling-below)
        if a==0:lo=hi=e-below
        if a==1:
            X=cd(5*o-1536,3)
            lo=max(lo,129+cd(X,2)-below,e-170-below)
        for v in range(max(0,lo),min(n[a],hi)+1):
            if tail:
                forced=max(0,v+2*tail[0]-n[a])
                if 2*cd(forced,2)>min(caps[512>>a],n[a]-v):continue
            walk(a-1,[v]+tail)
    walk(8,[])
    print("o",o,"profiles (layer cuts / overlap / common-coset ball cuts)",
          counts,"survivor ranges (even E, odd E, signed K needed, "
          "signed even K needed, signed odd K needed)",
          [(min(t),max(t)) if t else None for t in ranges],flush=True)

for o in range(321,329):solve(o)
```
