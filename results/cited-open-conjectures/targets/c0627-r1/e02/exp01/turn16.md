```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Strengthen the transfer to the completed 34-pair case. Reserve two real
# pairs at i,j and put ONE virtual pair at i or j back into the bulk.
# The same reserve must realize each T22 target both with and without the
# virtual pair. Its realization may depend on the target. Choosing a removed
# cell for the virtual pair ensures that the new bulk still has caps <=3.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned;
using T=unsigned long long;
const U F=(1u<<25)-1;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int g[25],co[6];
int add(int a,int b){
    int p=a&63,r=b&63,c=a>>6&63,d=b>>6&63,e=p&r;
    return (p^r)|((c^d^e)<<6)|(((a>>12)^(b>>12)^(c&d)^((c^d)&e))<<12);
}
int neg(int a){
    int p=a&63,c=a>>6&63;
    return p|((p^c)<<6)|(((a>>12)^(p|c))<<12);
}
struct Rep{U o;int w;};
vector<Rep> reps;
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++){
        g[i]=A[i/5]+8*A[i%5];
        for(int k=0;k<6;k++)if(g[i]>>k&1)co[k]|=1u<<i;
    }
    using Perm=array<array<U,32>,5>;
    vector<Perm> perms;
    array<int,3>a={1,2,3};
    do{array<int,3>b={1,2,3};
        do{array<int,5>r={0,a[0],a[1],a[2],4},c={0,b[0],b[1],b[2],4};
            for(int t=0;t<2;t++){
                Perm z{};
                for(int i=0;i<5;i++)for(int m=1;m<32;m++){
                    int j=ix(m);
                    z[i][m]=z[i][m&(m-1)]|(1u<<(t?5*c[j]+r[i]:5*r[i]+c[j]));
                }
                perms.push_back(z);
            }
        }while(next_permutation(b.begin(),b.end()));
    }while(next_permutation(a.begin(),a.end()));
    vector<unsigned char> seen(1u<<25);
    for(U hole=31;hole<(1u<<25);){
        if(!seen[hole]){
            int w=0;
            for(auto &z:perms){
                U v=z[0][hole&31]|z[1][hole>>5&31]|z[2][hole>>10&31]|
                    z[3][hole>>15&31]|z[4][hole>>20&31];
                if(!seen[v]){seen[v]=1;++w;}
            }
            reps.push_back({F^hole,w});
        }
        U lo=hole&-hole,r=hole+lo;hole=r|(((hole^r)>>2)/lo);
    }
}
struct Goal{int n,z;};
vector<Goal> goals;
void build_goals(){
    T ans[12][64];for(auto &row:ans)for(auto &v:row)v=~T(0);
    for(int a=0;a<25;a++)for(int b=a+1;b<25;b++)for(int c=b+1;c<25;c++){
        U O=F^(1u<<a)^(1u<<b)^(1u<<c);
        int piv[7]={};U repr[7]={},base[25];int d=0;
        for(U m=O;m;m&=m-1){
            int i=ix(m),v=g[i]|64;U y=1u<<i;
            while(v){
                int j=31-__builtin_clz(v);
                if(!piv[j]){piv[j]=v;repr[j]=y;break;}
                v^=piv[j];y^=repr[j];
            }
            if(!v)base[d++]=y;
        }
        T res[12][64]={};U y=0;
        for(int i=0;i<(1<<d);i++){
            if(i)y^=base[ix(i)];int p=0,k=0;
            for(int j=0;j<6;j++){
                int v=wt(y&co[j]);p|=((v>>1)&1)<<j;k|=((v>>2)&1)<<j;
            }
            res[wt(y)/2][p]|=T(1)<<k;
        }
        for(int n=0;n<12;n++)for(int j=0;j<64;j++)ans[n][j]&=res[n][j];
    }
    for(int n=0;n<12;n++)for(int p=0;p<64;p++)for(T w=ans[n][p];w;w&=w-1)
        goals.push_back({2*n,(p<<6)|(__builtin_ctzll(w)<<12)});
    if(goals.size()!=31)abort();
}
unsigned char reachable[21][1<<18];
vector<int> touched;
void fillO(U O){
    for(int k:touched)reachable[k>>18][k&((1<<18)-1)]=0;
    touched.clear();
    int cells[20],n=0;for(U m=O;m;m&=m-1)cells[n++]=ix(m);
    if(n!=20)abort();
    U y=0;int z=0,j=0;
    for(U t=0;t<(1u<<20);t++){
        if(t){
            int k=ix(t);y^=1u<<k;
            if(y>>k&1){z=add(z,g[cells[k]]);++j;}
            else{z=add(z,neg(g[cells[k]]));--j;}
        }
        if(!reachable[j][z]){
            reachable[j][z]=1;touched.push_back((j<<18)|z);
        }
    }
}
bool has(int n,int z){return n>=0 && n<=20 && reachable[n][z];}
struct Reserve{
    int n=0;
    array<int,125> z{},len{};
    void push(int i){
        int count=n;
        for(int k=0;k<count;k++){
            z[n]=add(z[k],g[i]);len[n++]=len[k]+1;
            z[n]=add(z[k],add(g[i],g[i]));len[n++]=len[k]+2;
        }
    }
    Reserve(){n=1;}
    bool target(int k,int a)const{
        for(auto f:goals){
            int z=add(f.z,a);bool success=false;
            for(int u=0;u<n;u++)if(has(f.n+k-len[u],add(z,neg(this->z[u])))){
                success=true;break;
            }
            if(!success)return false;
        }
        return true;
    }
    bool virtuals(int a,int b=-1)const{
        int u=add(g[a],g[a]);
        if(!target(0,0) || !target(2,u))return false;
        if(b<0)return true;
        int v=add(g[b],g[b]);
        return target(2,v) && target(4,add(u,v));
    }
};
U adj[25],O;
int cap[25],model[25];
int ub(U p){int z=0;for(;p;p&=p-1)z+=cap[ix(p)];return z;}
bool clique(U pool,int need,U chosen){
    if(need<=0){
        int left=35;
        for(int i=0;i<25;i++){model[i]=(chosen>>i&1)?min(cap[i],left):0;left-=model[i];}
        if(left)abort();
        return true;
    }
    int bound=0;
    for(U p=pool;p;){
        U a=p;int mx=0;
        while(a){
            int i=ix(a);U b=1u<<i;p^=b;a&=~(adj[i]|b);mx=max(mx,cap[i]);
        }
        bound+=mx;
    }
    if(bound<need)return false;
    while(ub(pool)>=need){
        int i=ix(pool);U b=1u<<i;pool^=b;
        if(clique(pool&adj[i],need-cap[i],chosen|b))return true;
    }
    return false;
}
struct Triple{int a,b,c;};
vector<Triple> cuts;
int mult(Triple t,int i){return (t.a==i)+(t.b==i)+(t.c==i);}
bool getmodel(U pool){
    if(!clique(pool,35,0))return false;
    for(auto t:cuts){
        int vs[]={t.a,t.b,t.c};
        bool violated=true;
        for(int v:vs)if(model[v]<mult(t,v)){violated=false;break;}
        if(!violated)continue;
        // A bad matrix must omit at least one unit of this reserve.
        // Branch on upper bounds, restoring them on every return.
        for(int k=0;k<3;k++){
            int v=vs[k];if(k && v==vs[k-1])continue;
            int old=cap[v];cap[v]=mult(t,v)-1;
            bool ok=getmodel(cap[v]?pool:pool^(1u<<v));
            cap[v]=old;if(ok)return true;
        }
        return false;
    }
    return true;
}
bool works3(int a,int b,int c){
    Reserve r;r.push(a);r.push(b);r.push(c);
    // Retain two of the three real pair positions as virtuals.
    return r.virtuals(a,b)||r.virtuals(a,c)||r.virtuals(b,c);
}
int main(){
    auto deadline=Clock::now()+chrono::seconds(263);
    setup();build_goals();
    long long easy=0,pairclosed=0,tripleclosed=0,left=0,models=0,limited=0;
    int serial=0,examples=0;
    for(auto rec:reps){
        if(Clock::now()>deadline)break;
        O=rec.o;fillO(O);
        Reserve none;
        if(none.target(0,0)){easy+=rec.w;++serial;continue;}
        U pool=0;
        for(int i=0;i<25;i++){
            Reserve r;r.push(i);
            if(!r.target(0,0))pool|=1u<<i;
        }
        if(wt(pool)*3<35){easy+=rec.w;++serial;continue;}
        for(U m=pool;m;m&=m-1){
            int i=ix(m);adj[i]=0;Reserve r;r.push(i);r.push(i);
            cap[i]=r.virtuals(i)?1:3;
        }
        for(U m=pool;m;m&=m-1){
            int i=ix(m);
            for(U n=m&(m-1);n;n&=n-1){
                int j=ix(n);Reserve r;r.push(i);r.push(j);
                if(!r.virtuals(i)&&!r.virtuals(j)){adj[i]|=1u<<j;adj[j]|=1u<<i;}
            }
        }
        cuts.clear();
        if(!getmodel(pool)){pairclosed+=rec.w;++serial;continue;}
        bool solved=false,limit=false;
        for(int iter=0;iter<100;iter++){
            if(Clock::now()>deadline || iter==99){limit=true;break;}
            ++models;bool found=false;
            for(int a=0;a<25&&!found;a++)if(model[a])
            for(int b=a;b<25&&!found;b++)if(model[b]>(a==b))
            for(int c=b;c<25&&!found;c++)if(model[c]>(a==c)+(b==c))
                if(works3(a,b,c)){cuts.push_back({a,b,c});found=true;}
            if(!found)break;
            if(!getmodel(pool)){solved=true;break;}
        }
        if(solved)tripleclosed+=rec.w;
        else{
            left+=rec.w;if(limit)limited+=rec.w;
            if(examples++<5){
                printf("UNRESOLVED TRANSFER o=20 O=%u caps=",O);
                for(int i=0;i<25;i++)printf("%d",2*model[i]+int(O>>i&1));
                printf("\n");
            }
        }
        ++serial;
    }
    printf("o=20 processed=%d/%zu one_or_less=%lld two_real_one_virtual=%lld three_real_two_virtual=%lld unresolved_odd_sets=%lld budget_in_unresolved=%lld tested_models=%lld\n",
           serial,reps.size(),easy,pairclosed,tripleclosed,left,limited,models);
    if(serial==(int)reps.size() && easy+pairclosed+tripleclosed+left!=53130)abort();
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"transfer.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"transfer.cc"), "-o", str(p/"transfer")], check=True)
    out = subprocess.check_output([str(p/"transfer")], text=True, timeout=282)
    print(out, flush=True)
    import math
    import networkx as nx
    import numpy as np
    from itertools import product
    A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
    P = (np.arange(32)[:,None]>>np.arange(5))&1
    for line in out.splitlines():
        if not line.startswith("UNRESOLVED"): continue
        M = np.array(list(map(int,line.split("caps=")[1]))).reshape(5,5)
        assert M.sum()==90 and (M%2).sum()==20
        def margins(bound):
            out = []
            for a,b,c,d in product(*(range(int(h)+1) for h in bound[:4])):
                e=48-a-b-c-d
                if 0<=e<=bound[4] and all(z%8==0 for z in (c+d+e,b+d+e,b+c+e)):
                    out.append((a,b,c,d,e))
            return out
        R,C=margins(M.sum(1)),margins(M.sum(0))
        H=P@M
        cert=bytearray()
        pair=None
        for r in R:
            for c in C:
                bad=np.flatnonzero(P@r > np.minimum(H,c).sum(axis=1))
                if not len(bad): pair=r,c;break
                cert.append(int(bad[0]))
            if pair:break
        if not pair:
            import base64,zlib
            print("VERIFIED N48=0",M.tolist(),len(R),len(C),
                  "lexicographic R-major cuts",base64.b85encode(zlib.compress(cert,9)).decode())
            break
        r,c=pair
        G=nx.DiGraph()
        for i in range(5):
            G.add_edge(10,i,capacity=r[i]);G.add_edge(i+5,11,capacity=c[i])
            for j in range(5):G.add_edge(i,j+5,capacity=int(M[i,j]))
        val,F=nx.maximum_flow(G,10,11)
        Z=np.array([[F[i][j+5] for j in range(5)] for i in range(5)])
        assert val==Z.sum()==48 and np.all(Z<=M)
        assert not np.any((Z.sum(0)@A)%8) and not np.any((Z.sum(1)@A)%8)
        print("FINE POSITIVE",M.tolist(),"selection",Z.tolist(),"indexed witnesses for selection",
              math.prod(math.comb(int(m),int(z)) for m,z in zip(M.flat,Z.flat)))
```
