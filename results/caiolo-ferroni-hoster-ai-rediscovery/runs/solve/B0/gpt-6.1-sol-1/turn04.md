```python
import os, sys, time, random
print("cwd:", os.getcwd(), flush=True)
print("saved tools present:", os.path.exists("dual_chow_tools.py"), flush=True)
exec(open("dual_chow_tools.py").read())

start=time.time()
found=None
tested=0
for q in [2,3,4,5,7,11,101]:
    Fs=[[1]]
    for r in range(1,25):
        gauss=[1]
        for j in range(1,r+1):
            gauss.append(gauss[-1]*(q**(r-j+1)-1)//(q**j-1))
        f=[0]*(r+1)
        h=[0]*r
        for j in range(r):
            c=gauss[j]*(-1)**(r-j+1)
            f=add(f,interval(Fs[j],r-j+1),c)
            h=add(h,interval(Fs[j],r-j),c)
        Fs.append(f)
        found=check(h,("projective geometry",r,q))
        tested+=1
        if found: break
    if found: break
print("Projective geometries:",tested,"elapsed",round(time.time()-start,2),flush=True)

S=[[1]]
A=[[1,1]]
partition_tested=0
for n in range(1,33):
    if found: break
    row=[0]*(n+1)
    for k in range(1,n+1):
        row[k]=(S[-1][k-1] if k-1<len(S[-1]) else 0)+(k*S[-1][k] if k<len(S[-1]) else 0)
    S.append(row)
    if n==1: continue
    a=[-(-1)**n]*(n+1)
    for k in range(1,n):
        a=add(a,interval(A[k-1],n-k+1),-row[k]*(-1)**(n-k))
    A.append(a)
    assert a[0]==a[-1]==0
    h=a[1:-1]
    if n==4: print("Partition lattice on 4 elements:",h,flush=True)
    found=check(h,("partition lattice",n))
    partition_tested+=1
print("Partition lattices:",partition_tested,"elapsed",round(time.time()-start,2),flush=True)

random.seed(903117)
paving_trials=0
while found is None and time.time()-start<225:
    r=random.randint(5,24)
    n=random.randint(r+1,min(65,3*r+10))
    h,_=UHF(r,n)
    blocks=[]
    universe=list(range(n))
    if random.random()<.35:
        blocks.append(frozenset(random.sample(universe,random.randint(r,n-1))))
    for unused in range(random.randint(5,90)):
        size=random.randint(r,min(n-1,r+7))
        B=frozenset(random.sample(universe,size))
        if all(len(B&A)<=r-2 for A in blocks): blocks.append(B)
    for B in blocks:
        _,fb=UHF(r-1,len(B))
        h=add(h,fb)
        h=add(h,boolean_augmented(r-1),-math.comb(len(B),r-1))
    paving_trials+=1
    found=check(h,("paving",r,n,[sorted(B) for B in blocks]))
print("Paving matroids:",paving_trials,"elapsed",round(time.time()-start,2),flush=True)
print("FOUND:",found)
```

