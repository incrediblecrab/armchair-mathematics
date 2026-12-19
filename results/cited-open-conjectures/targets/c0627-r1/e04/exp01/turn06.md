```python
import itertools, math, collections, pathlib, subprocess, tempfile
import numpy as np

# Build an exact, reusable margin-pair bank by centering at half the
# vertex capacities.  If v is a degree vector, put F=2R-v (sum F=6).
# For a row set I and column set J the two opposite flow cuts are
# equivalent to |F(I)+G(J)-6| <= M(I,J)+M(I^c,J^c).
# The right side counts each cell at most once, so the global loss budget
# is charged only once, unlike two independent rectangle lower bounds.

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;
using V=array<int,5>;
int main(){
  int mx[2][32]{}, rad[2]{}, freq[2][200]{};
  for(auto &side:mx)for(int &x:side)x=-1000;
  // v_i mod 32 determines every centered deviation. Shifting v_i by
  // 32 shifts R_i by 16, preserving its scalar and its deviation.
  // Sort just the three exchangeable coordinates for speed; restore
  // their permutations when recording the per-mask maxima.
  for(int a=0;a<32;a++)for(int b=0;b<32;b++)for(int c=b;c<32;c++)
  for(int d=c;d<32;d++){
    int e=(186-a-b-c-d)%32; if(e<0)e+=32;
    V v={a,b,c,d,e};
    // Add multiples of 32 summing to the missing degree; nonnegativity
    // need not be imposed here: the empty/full flow cuts enforce it.
    v[0]+=186-a-b-c-d-e;
    int best=10000; V F{};
    for(int t=0;t<16;t++){
      V base={(16-t)%16,t,t,t,(32-2*t)%16},fr{},idx={0,1,2,3,4};
      for(int k=0;k<5;k++){
        // Round (v_i/2+3/5-base_i)/16, with its exact fractional part.
        int g=5*v[k]+6-10*base[k];
        fr[k]=(g%160+160)%160;
        base[k]+=16*((g-fr[k])/160);
      }
      sort(idx.begin(),idx.end(),[&](int i,int j){return fr[i]!=fr[j]?fr[i]>fr[j]:i<j;});
      int need=96;for(int x:base)need-=x;
      assert(need%16==0 && need>=0 && need<=64);
      for(int k=0;k<need/16;k++)base[idx[k]]+=16;
      V f{};int score=0,check=0;
      for(int k=0;k<5;k++){f[k]=2*base[k]-v[k];score+=max(0,5*f[k]-6);check+=f[k];}
      assert(check==6);
      if(score<best){best=score;F=f;}
      if(t==0||t==15){
        int phase=(t!=0);rad[phase]=max(rad[phase],best);
        int mult=(b==d?1:(b==c||c==d?3:6));
        freq[phase][best]+=mult;
        V sorted=F;sort(sorted.begin()+1,sorted.begin()+4);
        do{
          int sums[32]={};
          for(int m=1;m<32;m++){
            int p=__builtin_ctz(m);sums[m]=sums[m^(1<<p)]+sorted[p];
          }
          for(int m=0;m<32;m++)mx[phase][m]=max(mx[phase][m],sums[m]);
        }while(next_permutation(sorted.begin()+1,sorted.begin()+4));
      }
    }
  }
  for(int t=0;t<2;t++){
    int total=0;for(int f:freq[t])total+=f;assert(total==1048576);
    cout<<rad[t]<<" "<<total<<"\n";
    for(int v:mx[t])cout<<v<<" ";cout<<"\n";
    for(int k=0;k<200;k++)if(freq[t][k])cout<<k<<":"<<freq[t][k]<<" ";cout<<"\n";
  }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)
    (p/"center.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"center.cpp"),"-o",str(p/"center")],check=True)
    lines=subprocess.check_output([str(p/"center")],text=True).splitlines()
H=np.array([[(i>>k)&1 for k in range(5)] for i in range(32)],dtype=int)
Umax=[np.fromstring(lines[k],dtype=int,sep=" ") for k in (1,4)]
print("exact one-side rounding score maxima (10 times positive discrepancy), class counts:",
      lines[0],lines[3])
print("per-mask maxima of F(I), zero-only and all-scalars:",[v.tolist() for v in Umax])
print("worst tail frequencies:",[s.split()[-8:] for s in (lines[2],lines[5])])
requirements=[]
for v in Umax:
    Q=v[:,None]+v[None,:]-6
    requirements.append(np.maximum(Q,Q[::-1,::-1]))
print("largest required opposite-corner capacity by pair bank:",[int(Q.max()) for Q in requirements])

# Prove entire labeled supports if their loss budgets alone suffice.
# No row/column sorting or permutation of the two special labels here.
# All 17-supports with >=15 quarter-positive cells have M=15*S-4E-D,
# |E|=16, |D|=5, and at most two E_i=3.
low=lambda h: np.maximum(h,15*h-np.minimum.reduce([np.full_like(h,69),14*h,
                    4*np.minimum.reduce([np.full_like(h,16),3*h,2*h+2])+np.minimum(5,3*h)]))
# Enumerate up to S3 x S3 and transpose, which preserve the kernel vector.
perms=[(0,)+s+(4,) for s in itertools.permutations((1,2,3))]
mp=np.array([[sum((m>>p[k]&1)<<k for k in range(5)) for m in range(32)] for p in perms])
def images(rows):
    a=mp[:,rows].copy()
    a[:,1:4].sort(axis=1)
    return a@np.array([1,32,1024,32768,1048576])
def tr(rows): return tuple(sum((v>>j&1)<<i for i,v in enumerate(rows)) for j in range(5))
def rows(a): return tuple((a>>(5*i))&31 for i in range(5))
def rowmult(a):
    s=rows(int(a))[1:4]
    return 1 if s[0]==s[2] else (3 if s[0]==s[1] or s[1]==s[2] else 6)
bybits=collections.defaultdict(list)
for z in itertools.combinations_with_replacement(range(32),3):
    bybits[sum(i.bit_count() for i in z)].append(z)
cnt=collections.Counter(); examples={}; hist=collections.Counter()
for a,e in itertools.product(range(32),repeat=2):
    for z in bybits[17-a.bit_count()-e.bit_count()]:
        v=(a,)+z+(e,)
        code=sum(x<<(5*i) for i,x in enumerate(v))
        codes=images(v)
        if codes.min()!=code: continue
        tcodes=images(tr(v))
        if tcodes.min()<code: continue
        wt=sum(rowmult(x) for x in set(codes)|set(tcodes))
        N=H@H[list(v)]@H.T; bound=low(N+N[::-1,::-1])
        cnt["all"]+=wt
        # The 512 complementary mask pairs represent all 1024 cuts.
        for k,Q in enumerate(requirements):
            miss=np.count_nonzero(bound[:16]<Q[:16])
            hist[k,int(miss)]+=wt
            if miss==0:
                cnt[k]+=wt
                examples.setdefault(k,v)
print("complete labeled support certificates by uniform cut bank:",dict(cnt),"examples",examples)
assert cnt["all"]==math.comb(25,17)
for k in range(2):
    print("number of unresolved opposite-cut pairs / support frequency, best 12 bins",k,
          sorted((n,v) for (a,n),v in hist.items() if a==k)[:12])

# Actual candidate search: add each successful pair's complete cut
# disjunction and reuse the same bank without change on larger supports.
A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
V=np.array([-1,1,1,1,-2])
def compositions(n,k):
    if k==1: yield (n,);return
    for i in range(n+1):
        for q in compositions(n-i,k-1): yield (i,)+q
U=[]
for t in range(16):
    b=t*V%16
    U.extend(b+16*np.array(z) for z in compositions((96-b.sum())//16,5))
U=np.array(U,dtype=np.int16);T=(U@H.T).astype(np.int16)
assert len(U)==1015 and np.all(U@A%16==0)
rng=np.random.default_rng(12832105)
bank=[]; seenpairs=set()
def learn(pool):
    rem=np.arange(len(pool))
    for r,c in bank:
        rem=rem[~np.all(pool[rem]>=T[r,:,None]+T[c,None,:]-96,axis=(1,2))]
        if not len(rem):break
    old=len(pool)-len(rem);added=0
    while len(rem):
        L=pool[rem[0]];dr=L[[1,2,4,8,16],31];dc=L[31,[1,2,4,8,16]]
        def order(v):
            good=np.flatnonzero(np.all(U<=v,axis=1))
            return good[np.argsort(np.maximum(10*U[good]-5*v-6,0).sum(1),kind="stable")]
        ri,ci=order(dr),order(dc)
        f=None
        for r in ri:
            ok=np.all(T[ci]<=(96+L-T[r,:,None]).min(axis=0),axis=1)
            if ok.any(): f=(int(r),int(ci[ok.argmax()]));break
        if f is None:
            M=L[np.ix_([1,2,4,8,16],[1,2,4,8,16])]
            cuts=np.minimum(U[:,None,:],(H@M)[None,:,:]).sum(2)
            assert all(np.all((t[None,:]>cuts).any(1)) for t in T)
            print("CERTIFIED N96=0; original matrix:",M.tolist(),flush=True)
            return old,added,False
        r,c=f; assert f not in seenpairs
        seenpairs.add(f);bank.append(f);added+=1
        keep=~np.all(pool[rem]>=T[r,:,None]+T[c,None,:]-96,axis=(1,2))
        assert not keep[0];rem=rem[keep]
    return old,added,True
for n in (17,18,19,20,21,22,23,24,25):
    Ls=[]; cert=[0,0]
    for k in range(500):
        p=int(rng.integers(15,min(20,n)+1))
        ix=rng.permutation(25)[:n]
        B=np.zeros(25,dtype=int); B[ix[:p]]=1
        np.add.at(B,rng.choice(np.repeat(ix[:p],2),35-p,replace=False),1)
        D=np.zeros(25,dtype=int)
        np.add.at(D,rng.choice(np.repeat(ix,2+(B[ix]>0)),3*n-46,replace=False),1)
        M=4*B-D;M[ix]+=3;M=M.reshape(5,5)
        assert M.sum()==186 and (M>0).sum()==n and (M//4).sum()==35
        L=H@M@H.T;Ls.append(L.astype(np.int16))
        mass=L+L[::-1,::-1]
        for j,Q in enumerate(requirements): cert[j]+=int(np.all(mass>=Q))
    old,added,done=learn(np.stack(Ls))
    print("support",n,"of 500: uniform cut certificates",cert,"covered by prior bank",old,
          "pairs added",added,"bank size",len(bank),"complete",done,flush=True)
    if not done:break
```
