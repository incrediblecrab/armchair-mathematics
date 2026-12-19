```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Exhaust the stratum where all within-site tag differences lie in one
# common line <1> of F_2^2. The bulk tag can still vary arbitrarily by site.
sites = [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(2,0,0),(0,2,0),
         (0,0,1),(1,0,1),(0,1,1),(1,1,1)]
def plane(points):
    d = len(points)
    w = np.indices((9,)*d,dtype=np.int8).reshape(d,-1).T
    h = w.sum(axis=1)
    xy = (w @ np.array([s[:2] for s in points],dtype=np.int16)) % 8
    good = (h<=24)&(h%8==0)
    key = (64*h+8*xy[:,0]+xy[:,1])[good]
    ix = np.argsort(key)
    vals,starts = np.unique(key[ix],return_index=True)
    return dict(zip(vals,np.split(w[good][ix],starts[1:])))
lo,hi = plane(sites[:6]),plane(sites[6:])
parts = []
for L in (8,24):
    for k,b in hi.items():
        h,xy = divmod(int(k),64)
        x,y = divmod(xy,8)
        a = lo.get(64*(L-h)+8*((-x)%8)+(-y)%8)
        if a is not None:
            parts.append(np.column_stack((np.repeat(a,len(b),axis=0),np.tile(b,(len(a),1)))))
W = np.concatenate(parts)
assert np.all((W@np.array(sites))%8==0)
ev = np.all(W%2==0,axis=1)
EW = W[ev]//2
OW = W[~ev]
print("even and odd-site projected rows:",len(EW),len(OW),flush=True)

# For fixed c, every binary local spectrum contains that of a pure site
# or of c-1 bulk copies and one defect (only needed at even c).
# Verify this reduction directly, including both choices of bulk tag.
def binary_spectrum(m,n):
    return {(i+j,j%2) for i in range(m+1) for j in range(n+1)}
for m,n in it.product(range(8),repeat=2):
    c = m+n
    R = binary_spectrum(m,n)
    if (8,0) in R: continue
    assert c<=8
    reduced = [(c,0),(0,c)]
    if c and c%2==0: reduced += [(c-1,1),(1,c-1)]
    assert any(binary_spectrum(x,y)<=R for x,y in reduced)

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row { int x[10],p; };
vector<Row> E,O;
vector<U> et[2],ot[4];
int eb,ob,ng[4]={3,3,2,2},st[4]={0,3,6,8};
int a[10],c[10];
U dot1[64], halfprofiles=0, linearpass=0, configurations=0, oddscreens=0;
U hist[11]={};
int pop(int x){return __builtin_popcount((unsigned)x);}
int bit(U x){return __builtin_ctzll(x);}
void init(const vector<Row>& rows,int start,int n,int radix,vector<U>& table){
    int words=(rows.size()+63)/64, size=1;
    for(int j=0;j<n;j++) size*=radix;
    table.assign(size*words,0);
    for(int i=0;i<(int)rows.size();i++){
        int idx=0;
        for(int j=0;j<n;j++) idx=idx*radix+rows[i].x[start+j];
        table[idx*words+i/64]|=U(1)<<(i%64);
    }
    for(int step=1;step<size;step*=radix)
        for(int idx=0;idx<size;idx++) if(idx/step%radix)
            for(int b=0;b<words;b++)
                table[idx*words+b]|=table[(idx-step)*words+b];
}
int key(const int*v,int start,int n,int radix){
    int k=0;
    for(int j=start;j<start+n;j++) k=k*radix+v[j];
    return k;
}
// Return true only if there really is a pair of avoiding bulk tag functionals.
bool oddsolve(int M,int& aa,int& bb){
    const U*t[4];
    for(int j=0;j<4;j++) t[j]=&ot[j][key(c,st[j],ng[j],9)*ob];
    U possible_b=~U(0),bar[2]={}, already=0;
    for(int b=0;b<ob;b++){
        U z=t[0][b]&t[1][b]&t[2][b]&t[3][b];
        while(z){
            int id=64*b+bit(z);z&=z-1;
            const auto &w=O[id];
            U bp=U(1)<<w.p;
            if(already&bp) continue;
            bool split=false; int shift=0;
            for(int m=M;m;m&=m-1){
                int j=__builtin_ctz((unsigned)m);
                if(w.x[j] && w.x[j]<c[j]) {split=true;break;}
                if(w.x[j]==c[j]) shift^=1;
            }
            if(split) bar[0]|=bp,bar[1]|=bp;
            else bar[shift]|=bp;
            if(bar[0]&bar[1]&bp){
                already|=bp;
                possible_b &= dot1[w.p];
                if(!possible_b) return false;
            }
        }
    }
    while(possible_b){
        int b=bit(possible_b);possible_b&=possible_b-1;
        U possible_a=~U(0);
        for(int val=0;val<2;val++){
            U bad=bar[val]&~dot1[b];
            while(bad && possible_a){
                int p=bit(bad);bad&=bad-1;
                possible_a &= val ? ~dot1[p] : dot1[p];
            }
        }
        if(possible_a){ aa=bit(possible_a);bb=b;return true; }
    }
    return false;
}
// The ten unknown bits mark even-capacity sites with a single defect.
// For an even projected witness to fail, every partially selected site
// must be unmarked, and an odd number of fully selected sites marked.
bool equation(int *basis,int v){
    while(v&1023){
        int k=__builtin_ctz((unsigned)(v&1023));
        if(!basis[k]){basis[k]=v;return true;}
        v^=basis[k];
    }
    return !v;
}
bool visit(int d){
    halfprofiles++;
    int basis[10]={}, zeros=0,must=0;
    for(int i=0;i<10;i++){
        if(a[i]==0){zeros|=1<<i;equation(basis,1<<i);}
        if(a[i]==4){must|=1<<i;equation(basis,1024|(1<<i));}
    }
    const U* l=&et[0][key(a,0,5,5)*eb];
    const U* r=&et[1][key(a,5,5,5)*eb];
    for(int b=0;b<eb;b++){
        U z=l[b]&r[b];
        while(z){
            const auto &w=E[64*b+bit(z)];z&=z-1;
            int full=0,partial=0;
            for(int j=0;j<10;j++) if(w.x[j]){
                if(w.x[j]==a[j]) full|=1<<j; else partial|=1<<j;
            }
            partial&=~zeros;zeros|=partial;
            if(partial&must) return false;
            for(;partial;partial&=partial-1)
                if(!equation(basis,partial&-partial))return false;
            if(!equation(basis,1024|full))return false;
        }
    }
    linearpass++;
    int freeMask=0;
    for(int j=0;j<10;j++)if(!basis[j])freeMask|=1<<j;
    for(int f=freeMask;;f=(f-1)&freeMask){
        int M=f;
        for(int j=9;j>=0;j--)if(basis[j] && (pop(basis[j]&(1024|M))&1))
            M|=1<<j;
        int available=1023&~M;
        if(pop(available)>=d){
            int needed=(~0u)&((a[4]==0?16:0)|(a[5]==0?32:0));
            for(int e=available;;e=(e-1)&available){
                if(pop(e)==d && (e&needed)==needed){
                    for(int j=0;j<10;j++) c[j]=2*a[j]+((e>>j)&1);
                    configurations++;hist[pop(M)]++;
                    int u,v;
                    if(oddsolve(M,u,v)){
                        printf("MODEL %d %d %d",M,u,v);
                        for(int x:c)printf(" %d",x);
                        puts("");fflush(stdout);return true;
                    }
                    oddscreens++;
                }
                if(!e)break;
            }
        }
        if(!f)break;
    }
    return false;
}
int main(){
    for(int p=0;p<64;p++)for(int f=0;f<64;f++)
        if(pop(p&f)%2)dot1[p]|=U(1)<<f;
    int ne,no;scanf("%d%d",&ne,&no);
    for(int i=0;i<ne+no;i++){
        Row w{};for(int &x:w.x)scanf("%d",&x);
        int j=0;
        for(int k:{3,4,5,7,8,9})w.p|=(w.x[k]%2)<<(j++);
        (i<ne?E:O).push_back(w);
    }
    eb=(ne+63)/64;ob=(no+63)/64;
    init(E,0,5,5,et[0]);init(E,5,5,5,et[1]);
    for(int j=0;j<4;j++)init(O,st[j],ng[j],9,ot[j]);
    for(int v=0;v<9765625;v++){
        int sum=0,q=v,n4=0;
        for(int j=0;j<10;j++){a[j]=q%5;q/=5;sum+=a[j];n4+=a[j]==4;}
        int d=47-2*sum;
        if(d<=0 || d>10-n4)continue;
        if(visit(d))return 0;
    }
    printf("EXHAUSTED half-capacity arrays %llu; passed even linear equations %llu; "
           "exact (capacities,defect sites) requiring odd rows %llu; excluded %llu\n",
           (unsigned long long)halfprofiles,(unsigned long long)linearpass,
           (unsigned long long)configurations,(unsigned long long)oddscreens);
    printf("even survivors by number of defect sites:");
    for(U x:hist)printf(" %llu",(unsigned long long)x);
    puts("");
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path/'s.cpp').write_text(src)
    cc = shutil.which('c++') or shutil.which('g++')
    assert cc, "C++ compiler unavailable"
    subprocess.run([cc,'-O3','-std=c++17',str(path/'s.cpp'),'-o',str(path/'s')],check=True)
    data = (f"{len(EW)} {len(OW)}\n"+'\n'.join(' '.join(map(str,w)) for w in it.chain(EW,OW))).encode()
    res = subprocess.run([str(path/'s')],input=data,stdout=subprocess.PIPE,timeout=255,check=True)
    msg = res.stdout.decode()
    print(msg,flush=True)
if msg.startswith("MODEL"):
    M,a,b,*caps = map(int,msg.split()[1:])
    ms = [[0]*4 for _ in sites]
    free = [3,4,5,7,8,9]
    for i,c in enumerate(caps):
        j = free.index(i) if i in free else None
        t = 0 if j is None else ((a>>j)&1)+2*((b>>j)&1)
        defect = (M>>i)&1
        ms[i][t],ms[i][t^1] = c-defect,defect
    dp = np.zeros((25,8,8,8,4),dtype=np.int64)
    dp[0,0,0,0,0]=1
    for xyz,m in zip(sites,ms):
        for t,n in enumerate(m):
            for _ in range(n):
                dp[1:]+=np.roll(dp[:-1],xyz,axis=(1,2,3))[...,np.arange(4)^t]
    assert int(dp[24].sum())==math.comb(47,24)
    print("multiplicities, indexed N8 and N24:",ms,int(dp[8,0,0,0,0]),int(dp[24,0,0,0,0]))
    assert dp[8,0,0,0,0]==dp[24,0,0,0,0]==0
```
