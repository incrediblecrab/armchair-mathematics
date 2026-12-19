```python
import hashlib
import shutil
import subprocess
import tempfile
from itertools import product
from math import comb
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching, maximum_flow

def experiment(work):
    pc = np.array([i.bit_count() for i in range(1024)], dtype=np.int16)
    levels = [np.flatnonzero(pc == k).astype(np.int32) for k in range(11)]
    def weight(c):
        return comb(10, c[0]) * comb(10, c[2])
    def flags(c):
        x, m, y = c
        return (x >= 6 and y + (m >> 1).bit_count() <= 5,
                x + (m & 3).bit_count() >= 7 and y <= 4)
    def conflict(c, d):
        x, m, y = c
        X, M, Y = d
        i = max(0, x+X-10) + (m&M).bit_count() + max(0, y+Y-10)
        return min(i, 23-x-X-y-Y-m.bit_count()-M.bit_count()+i) < 2
    cells = list(product(range(11), range(8), range(11)))
    A = [c for c in cells if flags(c) == (True, False)]
    B = [c for c in cells if flags(c) == (False, True)]
    W = sum(map(weight, A))
    s = len(A)+len(B)
    cross = [(i,j) for i,b in enumerate(B) for j,a in enumerate(A) if conflict(b,a)]
    ed = ([(s,i,weight(b)) for i,b in enumerate(B)] +
          [(len(B)+j,s+1,weight(a)) for j,a in enumerate(A)] +
          [(i,len(B)+j,W+1) for i,j in cross])
    r,c,f = zip(*ed)
    fl = maximum_flow(coo_matrix((f,(r,c)),shape=(s+2,s+2),dtype=np.int32).tocsr(),s,s+1)
    assert fl.flow_value == W == 356664
    flow = fl.flow.tocsr()
    support = [(i,j,int(flow[i,len(B)+j])) for i,j in cross if flow[i,len(B)+j]>0]
    def layout(side):
        data = [(levels[x][:,None] | (m<<10) | (levels[y][None,:]<<13)).ravel()
                for x,m,y in side]
        return np.cumsum([0]+[len(a) for a in data[:-1]],dtype=np.int32), np.concatenate(data)
    ob,mb = layout(B)
    oa,ma = layout(A)
    rng = np.random.default_rng(23202)
    tables = {}
    def table(x,X):
        if (x,X) not in tables:
            ok = pc[levels[x][:,None] & levels[X][None,:]] == max(0,x+X-10)
            tables[x,X] = np.nonzero(ok)[1].astype(np.int32).reshape(len(levels[x]),-1)
        return tables[x,X]
    rows,cols = [],[]
    for i,j,f in support:
        for rev in (False,True):
            b,a,bo,ao = (A[j],B[i],oa[j],ob[i]) if rev else (B[i],A[j],ob[i],oa[j])
            x,m,y = b
            X,M,Y = a
            t1,t2 = table(x,X),table(y,Y)
            ids = np.arange(weight(b),dtype=np.int32)
            h,k = ids//len(levels[y]),ids%len(levels[y])
            for _ in range((5*f+weight(b)-1)//weight(b)):
                a1 = t1[h,rng.integers(t1.shape[1],size=len(h),dtype=np.int32)]
                a2 = t2[k,rng.integers(t2.shape[1],size=len(k),dtype=np.int32)]
                u,v = ids+bo,ao+a1*len(levels[Y])+a2
                rows.append(v if rev else u)
                cols.append(u if rev else v)
    rr,cc=np.concatenate(rows),np.concatenate(cols)
    del rows,cols
    G=coo_matrix((np.ones(len(rr),np.bool_),(rr,cc)),shape=(W,W)).tocsr()
    del rr,cc
    mate=maximum_bipartite_matching(G,perm_type="column")
    assert np.array_equal(np.sort(mate),np.arange(W))
    del G
    def profile(z):
        return (9*((z>>2)&524287)+3*(2-pc[z&3])+pc[z>>21]).astype(np.int32)
    pb,pa=profile(mb),profile(ma[mate])
    key,n=np.unique((pb.astype(np.int64)<<32)|pa,return_counts=True)
    records=np.column_stack((key>>32,key&0xffffffff,n)).astype("<u4")
    dig=hashlib.sha256(records.tobytes()).hexdigest()
    print("initial exclusive flow",int(n.sum()),"arcs",len(key),"digest",dig,flush=True)
    records.tofile(work/"pairs.bin")
    (work/"cover.cpp").write_text(source)
    compiler=shutil.which("g++") or shutil.which("clang++")
    assert compiler
    subprocess.run([compiler,"-O3","-std=c++17","cover.cpp","-o","cover"],cwd=work,check=True)
    subprocess.run([str(work/"cover")],cwd=work,check=True,timeout=260)
    digest=hashlib.sha256()
    with (work/"cover.bin").open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            digest.update(block)
    print("cover SHA256 (uint32 cost,length,A-id,[B-id],outsider ids):",digest.hexdigest())

source=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int L=19,Z=1<<L,M=Z-1,N=9*Z,INF=INT_MAX;
int cut[Z][20],own[N],best[N],deg[N],total[N];
uint8_t rankz[Z],cat[N],ww[N],supply[N],used[N];
array<int,3> down_[N];
vector<int> order_;
long long repairs=0,queries=0;
inline int pc(int z){return __builtin_popcount((unsigned)z);}
inline bool bad(int i,int j){
    int z=i/9,w=j/9,h=0,D=0;
    for(int b=0;b<L;b++){h+=((z>>b)&1)+((w>>b)&1)-1;D=max(D,h);}
    return D<i%9/3+j%9/3 || D+L-rankz[z]-rankz[w]<i%3+j%3;
}
inline int cap(int z,int u,int v,int U,int V,int k){
    int d=max(u+U,v+V+rankz[z]+k-L)-1;
    if(d<0 || k>L-rankz[z]+d)return -1;
    return cut[(M^z)|cut[z][min(d,(int)rankz[z])]][k];
}
// Componentwise later one-positions: intersection of two dominance ideals.
inline int meet(int a,int b){
    if(a==b)return a;
    int x=0;
    while(a!=b){
        int p=a&-a,q=b&-b;
        x|=max(p,q);a^=p;b^=q;
    }
    return x|a;
}
struct Caps{int b[180];};
void restrictTo(Caps& c,int i,bool initial){
    int z=i/9,u=i%9/3,v=i%3;
    for(int uv=0;uv<9;uv++)for(int k=0;k<=L;k++){
        int& x=c.b[uv*20+k];
        if(!initial && x<0)continue;
        int y=cap(z,u,v,uv/3,uv%3,k);
        x=initial||y<0?y:meet(x,y);
    }
}
inline bool live(int priority){return priority==INF || supply[order_[priority]];}
int repair(int id){
    int old=best[id];
    if(live(old))return old;
    ++repairs;
    int ans=own[id];
    if(ans!=INF&&!supply[id])ans=INF;
    int z=id/9,bits=z&~(z>>1)&(M>>1);
    while(bits){
        int bit=bits&-bits;bits^=bit;
        int j=id+9*bit;
        if(best[j]<ans)ans=min(ans,repair(j));
    }
    return best[id]=ans;
}
int first(const Caps& c){
    ++queries;
    int ans=INF;
    for(int uv=0;uv<9;uv++)for(int k=0;k<20;k++){
        int b=c.b[uv*20+k];
        if(b<0)continue;
        int i=9*b+uv;
        if(best[i]<ans)ans=min(ans,repair(i));
    }
    return ans==INF?-1:order_[ans];
}
struct Group{int a,b,w;};
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    auto start=chrono::steady_clock::now();
    auto secs=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int z=0;z<Z;z++){
        rankz[z]=pc(z);unsigned f=z;
        for(int k=0;k<=L;k++){cut[z][k]=z^f;f&=f-1;}
    }
    vector<Group> groups;
    for(int i=0;i<N;i++){
        int z=i/9,u=i%9/3,v=i%3;
        bool A=2-u+pc(z&255)>=6 && pc(z>>9)+v<=5;
        bool B=2-u+pc(z&1023)>=7 && pc(z>>11)+v<=4;
        cat[i]=A+2*B;ww[i]=(1+(u==1))*(1+(v==1));
        if(bad(i,i)){assert(!A&&!B);cat[i]=4;}
        if(cat[i]<4){
            down_[i][0]=ww[i]; // all self-compatible
            if(!A)down_[i][1]=ww[i]; // all outside A
            if(!A&&!B)down_[i][2]=ww[i];
        }
        if(!cat[i]){order_.push_back(i);supply[i]=ww[i];}
        if(cat[i]==3)groups.push_back({i,-1,ww[i]});
    }
    FILE* f=fopen("pairs.bin","rb");assert(f);
    int triple[3];
    while(fread(triple,sizeof(int),3,f)==3){
        int b=triple[0],a=triple[1],w=triple[2];
        assert(cat[a]==1 && cat[b]==2 && bad(a,b) && w>0);
        used[a]+=w;used[b]+=w;groups.push_back({a,b,w});
    }
    fclose(f);
    for(int i=0;i<N;i++)if(cat[i]==1||cat[i]==2)assert(used[i]==ww[i]);
    fill(used,used+N,0);
    for(int r=0;r<L;r++)for(int z=Z-1;z>=0;--z){
        if(rankz[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1))||(z&(b<<1)))continue;
        for(int uv=0;uv<9;uv++)for(int c=0;c<3;c++)
            down_[9*z+uv][c]+=down_[9*(z+b)+uv][c];
    }
    for(int i=0;i<N;i++)if(cat[i]<4){
        int z=i/9,u=i%9/3,v=i%3,c=cat[i]==0?0:1;
        if(cat[i]==2)c=2;
        for(int uv=0;uv<9;uv++)for(int k=0;k<=L;k++){
            int b=cap(z,u,v,uv/3,uv%3,k);
            if(b>=0){
                deg[i]+=down_[9*b+uv][c];
                total[i]+=down_[9*b+uv][2];
            }
        }
    }
    sort(order_.begin(),order_.end(),[](int a,int b){
        return deg[a]!=deg[b]?deg[a]<deg[b]:a<b;
    });
    sort(groups.begin(),groups.end(),[](Group x,Group y){
        if(deg[x.a]!=deg[y.a])return deg[x.a]<deg[y.a];
        if(x.a!=y.a)return x.a<y.a;
        return x.b<y.b;
    });
    fill(own,own+N,INF);
    for(int k=0;k<(int)order_.size();++k)own[order_[k]]=k;
    for(int i=N-1;i>=0;--i){
        int z=i/9,bits=z&~(z>>1)&(M>>1),o=own[i];
        while(bits){int b=bits&-bits;bits^=b;o=min(o,best[i+9*b]);}
        best[i]=o;
    }
    printf("initialized %.2fs; anchor groups %zu; outsiders %zu\n",secs(),groups.size(),order_.size());
    FILE* out=fopen("cover.bin","wb");assert(out);
    long long cost=0,ng=0,checks=0,rem=1815264;
    int skipped=0;bool cutoff=false;
    for(int gi=0;gi<(int)groups.size();gi++){
        if((gi%10000)==0 && secs()>225)cutoff=true;
        if(gi%100000==0)printf("progress %d cost %lld remaining %lld repairs %lld time %.1f\n",
                                  gi,cost,rem,repairs,secs());
        auto [a,b,w]=groups[gi];
        Caps base;
        if(!cutoff&&rem){restrictTo(base,a,true);if(b>=0)restrictTo(base,b,false);}
        while(w){
            vector<int> g{a};if(b>=0)g.push_back(b);
            int take=w;
            if(!cutoff&&rem){
                Caps c=base;
                while(true){
                    int j=first(c);if(j<0)break;
                    assert(supply[j]);
                    g.push_back(j);take=min(take,(int)supply[j]);restrictTo(c,j,false);
                }
            }else if(cutoff)skipped++;
            for(int j=0;j<(int)g.size();j++){
                used[g[j]]+=take;assert(used[g[j]]<=ww[g[j]]);
                if(cat[g[j]]==0){supply[g[j]]-=take;rem-=take;}
                for(int k=0;k<j;k++){assert(bad(g[k],g[j]));++checks;}
            }
            int len=g.size();assert(fwrite(&take,4,1,out)==1 && fwrite(&len,4,1,out)==1);
            assert(fwrite(g.data(),4,len,out)==(size_t)len);
            cost+=take;w-=take;ng++;
        }
    }
    fclose(out);assert(cost==1224392);
    long long verifyRem=0;int left=0,shown=0;
    for(int i=0;i<N;i++)if(cat[i]!=4){
        if(cat[i])assert(used[i]==ww[i]);
        else{assert(used[i]+supply[i]==ww[i]);verifyRem+=supply[i];left+=(supply[i]>0);}
    }
    assert(rem==verifyRem);
    printf("verified cost %lld groups %lld pair checks %lld residual weight %lld profiles %d cutoff-skipped %d time %.2f\n",
           cost,ng,checks,rem,left,skipped,secs());
    for(int i:order_)if(supply[i] && shown++<12)
        printf("residual id %d weight %d uncovered %d total conflict weight %d\n",i,ww[i],supply[i],deg[i]);
}
'''
with tempfile.TemporaryDirectory(prefix="anchor-cover23-",dir=".") as d:
    experiment(Path(d).resolve())
```
