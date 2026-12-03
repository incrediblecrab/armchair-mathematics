```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Exhaust profiles with at most two non-pure sites after local spectrum
# reduction. Unlike the common-line test, the two sites can use independent
# directions, three tags, or all four tags.
sites = [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(2,0,0),(0,2,0),
         (0,0,1),(1,0,1),(0,1,1),(1,1,1)]
def spectrum(m):
    R = [0]*(sum(m)+1)
    for u in it.product(*(range(v+1) for v in m)):
        x = 0
        for t,n in enumerate(u):
            if n&1: x ^= t
        R[sum(u)] |= 1<<x
    return tuple(R)

# Check the dominance reduction for every locally 8-free multiplicity
# vector, at ALL lengths. A tag translation/permutation is allowed here.
def shapes(c):
    if c <= 7: yield (c,0,0,0)
    if c in (2,4,6,8): yield (c-1,1,0,0)
    if c in (3,5,7,9): yield (c-2,1,1,0)
    if c == 4: yield (1,1,1,1)
reps = {c:[spectrum(z) for m in shapes(c) for z in set(it.permutations(m))]
        for c in range(10)}
for c in range(10):
    for m in it.product(range(8),repeat=4):
        if sum(m)!=c: continue
        R=spectrum(m)
        if c>=8 and R[8]&1: continue
        assert any(all((v&r)==v for v,r in zip(V,R)) for V in reps[c])

def plane(points):
    d=len(points)
    w=np.indices((10,)*d,dtype=np.int8).reshape(d,-1).T
    h=w.sum(axis=1)
    xy=(w @ np.array([s[:2] for s in points],dtype=np.int16))%8
    good=(h<=24)&(h%8==0)
    k=(64*h+8*xy[:,0]+xy[:,1])[good]
    ix=np.argsort(k)
    vals,starts=np.unique(k[ix],return_index=True)
    return dict(zip(vals,np.split(w[good][ix],starts[1:])))
lo,hi=plane(sites[:6]),plane(sites[6:])
parts=[]
for L in (8,24):
    for k,b in hi.items():
        h,xy=divmod(int(k),64)
        x,y=divmod(xy,8)
        a=lo.get(64*(L-h)+8*((-x)%8)+(-y)%8)
        if a is not None:
            parts.append(np.column_stack((np.repeat(a,len(b),axis=0),np.tile(b,(len(a),1)))))
W=np.concatenate(parts)
assert len(W)==58690
# A bulk shift at each site contributes a linear map on the six free
# parity bits. Enumerating its two 6-bit rows covers ALL bulk shifts.
free=[3,4,5,7,8,9]
pc=(W[:,free]%2)@(1<<np.arange(6))
assert len(np.unique(W%2,axis=0))==len(np.unique(pc))

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row{int w[10],p;};
struct Type{int c,R[10],m[4];};
vector<Row> W;
vector<int> ev,Q;
vector<Type> T;
vector<U> fit[5];
int nb,i1,i2,k,c[10],xid,yid;
U evenpass[3]{},seen[3]{},fullkill[3]{},labelkill[3]{},dot[64]{};
int pop(int x){return __builtin_popcount((unsigned)x);}
int first(U x){return __builtin_ctzll(x);}
int add(int a,int b){
    int z=0;
    for(int u=0;u<4;u++)if(a>>u&1)
        for(int v=0;v<4;v++)if(b>>v&1)z|=1<<(u^v);
    return z;
}
bool check(const int R[10][10]){
    seen[k]++;
    const U*t[5];
    for(int j=0;j<5;j++)t[j]=&fit[j][(10*c[2*j]+c[2*j+1])*nb];
    int H[64]={};
    for(int b=0;b<nb;b++){
        U z=t[0][b]&t[1][b]&t[2][b]&t[3][b]&t[4][b];
        while(z){
            const auto &w=W[64*b+first(z)];z&=z-1;
            int &v=H[w.p];
            v|=R[w.w[i1]][i2<0?0:w.w[i2]];
            if(v==15 || (w.p==0 && (v&1))){fullkill[k]++;return false;}
        }
    }
    for(int a=0;a<64;a++){
        U bs=~U(0);
        for(int p=0;p<64 && bs;p++){
            int low=pop(a&p)%2;
            if(H[p]&(1<<low))bs&=dot[p];
            if(H[p]&(4<<low))bs&=~dot[p];
        }
        if(bs){
            printf("MODEL %d %d %d %d %d %d",i1,xid,i2,yid,a,first(bs));
            for(int z:c)printf(" %d",z);
            puts("");fflush(stdout);return true;
        }
    }
    labelkill[k]++;return false;
}
bool pairsearch(int I,int J){
    i1=I;i2=J;k=(J<0?1:2);
    Q.clear();
    for(int i=0;i<10;i++)if(i!=I&&i!=J)Q.push_back(i);
    int n=Q.size(),N=1<<(2*n);
    // LUT gives all (r_i,r_j) realized by even projected witnesses
    // fitting the half-capacities of the pure sites.
    vector<uint32_t> lut(N);
    for(int id:ev){
        const auto&w=W[id];int idx=0;bool ok=true;
        for(int q:Q){int a=w.w[q]/2;if(a>3){ok=false;break;}idx=4*idx+a;}
        if(ok)lut[idx]|=1u<<(5*(w.w[I]/2)+(J<0?0:w.w[J]/2));
    }
    for(int st=1;st<N;st*=4)for(int x=0;x<N;x++)if(x/st%4)lut[x]|=lut[x-st];
    vector<vector<int>> bysum(3*n+1),par(n+1);
    for(int x=0;x<N;x++){
        int y=x,s=0;for(int j=0;j<n;j++){s+=y%4;y/=4;}
        bysum[s].push_back(x);
    }
    for(int e=0;e<(1<<n);e++)par[pop(e)].push_back(e);
    // Id 0 is the empty dummy. Orient the first special site canonically.
    // The global GL(2,2) sends a binary direction, or a ternary missing
    // direction, to 1. The second direction is then either 1 or 2.
    for(int X=1;X<(int)T.size();X++){
        if(T[X].m[0]!=1 || T[X].c!=4 || T[X].m[1]!=1 || T[X].m[2]!=1 || T[X].m[3]!=1){
            int d=(T[X].c%2 ? (T[X].m[1]==0?1:2) : (T[X].m[1]?1:2));
            if(d!=1)continue;
        }
        for(int Y=J<0?0:1;Y<(J<0?1:(int)T.size());Y++){
            xid=X;yid=Y;
            const auto&A=T[X];const auto&B=T[Y];
            int R[10][10]={};
            uint32_t zero=0;
            for(int u=0;u<=A.c;u++)for(int v=0;v<=B.c;v++){
                R[u][v]=add(A.R[u],B.R[v]);
                if(!(u%2) && !(v%2) && (R[u][v]&1))zero|=1u<<(5*(u/2)+v/2);
            }
            c[I]=A.c;if(J>=0)c[J]=B.c;
            for(int h=0;h<=3*n;h++){
                int d=47-A.c-B.c-2*h;
                if(d<0||d>n)continue;
                for(int idx:bysum[h]){
                    if(lut[idx]&zero)continue;
                    evenpass[k]++;
                    int z=idx,required=0,base[10];
                    for(int j=n-1;j>=0;j--){
                        base[j]=2*(z%4);z/=4;
                        if(base[j]==0&&(Q[j]==4||Q[j]==5))required|=1<<j;
                    }
                    for(int e:par[d])if((e&required)==required){
                        for(int j=0;j<n;j++)c[Q[j]]=base[j]+((e>>j)&1);
                        if(check(R))return true;
                    }
                }
            }
        }
    }
    return false;
}
int main(){
    int nr,nt;if(scanf("%d%d",&nr,&nt)!=2)return 2;
    W.resize(nr);T.resize(nt);nb=(nr+63)/64;
    for(int i=0;i<nr;i++){
        int odd=0;for(int &v:W[i].w){if(scanf("%d",&v)!=1)return 2;odd|=v;}
        if(scanf("%d",&W[i].p)!=1)return 2;
        if(!(odd&1))ev.push_back(i);
    }
    for(auto &t:T){
        if(scanf("%d",&t.c)!=1)return 2;
        for(int &v:t.m)if(scanf("%d",&v)!=1)return 2;
        for(int j=0;j<=t.c;j++)if(scanf("%d",&t.R[j])!=1)return 2;
    }
    for(int j=0;j<5;j++){
        fit[j].assign(100*nb,0);
        for(int id=0;id<nr;id++)for(int a=W[id].w[2*j];a<=9;a++)
            for(int b=W[id].w[2*j+1];b<=9;b++)
                fit[j][(10*a+b)*nb+id/64]|=U(1)<<(id%64);
    }
    for(int p=0;p<64;p++)for(int v=0;v<64;v++)if(pop(p&v)%2)dot[p]|=U(1)<<v;
    for(int i=0;i<10;i++)if(pairsearch(i,-1))return 0;
    for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)if(pairsearch(i,j))return 0;
    for(int k=1;k<=2;k++)
        printf("special sites %d: even-surviving half arrays %llu; legal expanded profiles %llu; "
               "one parity class sufficed %llu; remaining excluded by linear labels %llu\n",
               k,(unsigned long long)evenpass[k],(unsigned long long)seen[k],
               (unsigned long long)fullkill[k],(unsigned long long)labelkill[k]);
}
'''
types=[(0,0,0,0)]
for c in range(2,10):
    for d in (1,2):
        m=[0]*4
        if c%2:
            m[0]=c-2
            for t in (1,2,3):
                if t!=d: m[t]=1
        else:
            m[0]=c-1;m[d]=1
        types.append(tuple(m))
    if c==4: types.append((1,1,1,1))
data=(f"{len(W)} {len(types)}\n"+
      '\n'.join(' '.join(map(str,row)) for row in np.column_stack((W,pc)))+'\n'+
      '\n'.join(' '.join(map(str,(sum(m),*m,*spectrum(m)))) for m in types)).encode()
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/'s.cpp').write_text(src)
    subprocess.run([shutil.which('c++'),'-O3','-std=c++17',str(p/'s.cpp'),'-o',str(p/'s')],check=True)
    res=subprocess.run([str(p/'s')],input=data,stdout=subprocess.PIPE,timeout=265,check=True)
msg=res.stdout.decode()
print(msg,flush=True)
if msg.startswith("MODEL"):
    i,X,j,Y,a,b,*caps=map(int,msg.split()[1:])
    ms=[]
    dp=np.zeros((25,8,8,8,4),dtype=np.int64)
    dp[0,0,0,0,0]=1
    for v,(xyz,c) in enumerate(zip(sites,caps)):
        m=types[X] if v==i else types[Y] if v==j else (c,0,0,0)
        e=free.index(v) if v in free else None
        t=0 if e is None else ((a>>e)&1)+2*((b>>e)&1)
        row=tuple(m[u^t] for u in range(4))
        ms.append(row)
        for u,n in enumerate(row):
            for _ in range(n):
                dp[1:]+=np.roll(dp[:-1],xyz,axis=(1,2,3))[...,np.arange(4)^u]
    assert sum(map(sum,ms))==47 and int(dp[24].sum())==math.comb(47,24)
    print("multiplicities, indexed N8 and N24:",ms,int(dp[8,0,0,0,0]),int(dp[24,0,0,0,0]))
    assert dp[8,0,0,0,0]==dp[24,0,0,0,0]==0
```
