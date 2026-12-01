```python
exec(open("cfh_search_utils.py").read())
import random, time
random.seed(731)

MORE = r'''
def uniform_counts(r,n):
    return [[math.comb(k,j) for j in range(k+1)] if k<r
            else [math.comb(n,j) for j in range(r)]+[1] for k in range(r+1)]
def pg_counts(r,q):
    return [[gaussian(k,j,q) for j in range(k+1)] for k in range(r+1)]
def partition_counts(r):
    S=[[1]]
    for n in range(1,r+2):
        prev=S[-1]; row=[0]*(n+1)
        for k in range(1,n+1):
            row[k]=(prev[k-1] if k-1<len(prev) else 0)+(k*prev[k] if k<len(prev) else 0)
        S.append(row)
    # This represents the partition lattice on r+1 letters; intervals below
    # a flat need block-size types, so it is NOT used as a rank-regular lattice.
    return S
def product_trunc_h(factors, trunc_rank=None):
    rs=[len(C)-1 for C in factors]
    R=sum(rs) if trunc_rank is None else trunc_rank
    top=tuple(rs)
    states=[s for s in itertools.product(*(range(r+1) for r in rs))
            if sum(s)<R or (sum(s)==R and s==top)]
    states.sort(key=lambda s:(sum(s),s))
    F={}
    total=[0]*(R+1)
    for s in states:
        k=sum(s)
        if k==0: v=[1]
        else:
            agg=[[0]*(j+1) for j in range(k)]
            for t in itertools.product(*(range(a+1) for a in s)):
                if t==s: continue
                c=math.prod(C[a][b] for C,a,b in zip(factors,s,t))
                addmul(agg[sum(t)],F[t],c)
            v=[0]*(k+1)
            for j,a in enumerate(agg):
                c=-(-1)**(k-j)
                for shift in range(k-j+1): addmul(v,a,c,shift)
            trim(v)
        F[s]=v
        mult=math.prod(C[r][a] for C,r,a in zip(factors,rs,s))
        addmul(total,v,(-1)**(R-k)*mult,R-k)
    if R<sum(rs):
        # The new maximum has every retained flat below it.
        v=[0]*(R+1)
        agg=[[0]*(j+1) for j in range(R)]
        for s,f in F.items():
            mult=math.prod(C[r][a] for C,r,a in zip(factors,rs,s))
            addmul(agg[sum(s)],f,mult)
        for j,a in enumerate(agg):
            for shift in range(R-j+1): addmul(v,a,-(-1)**(R-j),shift)
        addmul(total,v)
    return trim(total)
'''
with open("cfh_product_utils.py","w") as f: f.write(MORE)
exec(MORE)
for r in range(1,8):
    assert product_trunc_h([uniform_counts(r,r+3)])==rank_regular_h(uniform_counts(r,r+3))
    assert product_trunc_h([uniform_counts(2,3),uniform_counts(r,r)],r+1)==product_trunc_h([uniform_counts(r,r),uniform_counts(2,3)],r+1)
print("Product recurrence sanity checks passed.")
start=time.time(); tested=0; found=None
for trial in range(1800):
    m=random.choice([2,2,3,3,4])
    specs=[]; factors=[]
    for i in range(m):
        r=random.randint(1,5 if m<4 else 3)
        if random.random()<.25 and r>1:
            q=random.choice([2,3,5,11])
            factors.append(pg_counts(r,q)); specs.append(("PG",r,q))
        else:
            n=random.choice([r,r+1,r+2,2*r,5*r,50*r,1000*r])
            factors.append(uniform_counts(r,n)); specs.append(("U",r,n))
    R=sum(len(C)-1 for C in factors)
    if R<5: continue
    tr=random.randint(5,R)
    h=product_trunc_h(factors,tr)
    tested+=1
    if nonreal_candidate(h):
        c=certificate(h)
        if c[0]<c[1]:
            found=(specs,tr,h,gamma(h),c); break
    if time.time()-start>235: break
print("Products/truncations tested:",tested,"seconds",round(time.time()-start,2))
print("COUNTEREXAMPLE:",found)
```

