```python
from pathlib import Path
from itertools import combinations
from collections import deque
import tempfile, subprocess, time, zlib, base64
import numpy as np

start_time=time.monotonic()
work=Path(tempfile.mkdtemp(prefix="core-census-",dir=".")).resolve()

def rotations(n,F):
    succ=[{} for _ in range(n)]
    for a,b,c in F:
        succ[a][b]=c; succ[b][c]=a; succ[c][a]=b
    return succ

def sphere_key(n,R):
    prof=[(len(ns),tuple(sorted(len(R[j]) for j in ns))) for ns in R]
    m=min(prof)
    roots=[v for v in range(n) if prof[v]==m]
    m2=min(prof[j] for i in roots for j in R[i])
    inv=[{b:a for a,b in ns.items()} for ns in R]
    best=None
    for i in roots:
        for j in R[i]:
            if prof[j]!=m2: continue
            for rot in (R,inv):
                q=[i]; num={i:0}; first={i:j}; s=[]
                for v in q:
                    a=first[v]; u=a
                    s.append(len(rot[v]))
                    while True:
                        if u not in num:
                            num[u]=len(q); q.append(u); first[u]=v
                        s.append(num[u]); u=rot[v][u]
                        if u==a: break
                key=bytes(s)
                if best is None or key<best: best=key
    return best

def cyc(a,b,c):
    return min((a,b,c),(b,c,a),(c,a,b))

def sphere_lists():
    old=[{(0,1,2),(0,3,1),(0,2,3),(1,3,2)}]
    for n in range(4,11):
        new={}
        for F in old:
            R=rotations(n,F)
            for x in range(n):
                r=[min(R[x])]
                while len(r)<len(R[x]): r.append(R[x][r[-1]])
                for i,j in combinations(range(len(r)),2):
                    a,b=r[i],r[j]
                    H=F.copy()
                    for h in range(i,j):
                        H.remove(cyc(x,r[h],r[h+1]))
                        H.add(cyc(n,r[h],r[h+1]))
                    H.add(cyc(x,a,n)); H.add(cyc(x,n,b))
                    S=rotations(n+1,H)
                    key=sphere_key(n+1,S)
                    if key not in new: new[key]=H
        old=[new[k] for k in sorted(new)]
        if n+1>=7:
            assert len(old)=={7:5,8:14,9:50,10:233,11:1249}[n+1]
            yield n+1, [tuple(sum(1<<j for j in ns) for ns in rotations(n+1,F)) for F in old]

def starfile(n):
    w=np.zeros((1,1),np.uint8)
    for _ in range(n-1):
        m=w.max(axis=1)
        w=np.concatenate([np.column_stack((w[m+1>=c],np.full(np.count_nonzero(m+1>=c),c,np.uint8)))
                          for c in range(4)])
    np.random.default_rng(7461).shuffle(w)
    w=(1<<w).astype(np.uint8)
    pc=np.array([i.bit_count() for i in range(16)],np.uint8)
    width=(len(w)+63)//64
    with (work/f"s{n}").open("wb") as out:
        for mask in range(1<<n):
            ids=[j for j in range(n) if mask>>j&1]
            p=pc[np.bitwise_or.reduce(w[:,ids],axis=1)]>=min(3,len(ids))
            d=np.packbits(p,bitorder="little").tobytes()
            out.write(d+b'\0'*(8*width-len(d)))
    return width

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,11>;
int n,W,full,T[11],N[11],ord[11],fwd[11],ix[11][11];
U* rows[2048],*stars[11],sure[12][11][2048];
vector<U> tab,lowbits;
unordered_set<U> tested;
set<U> results;
inline int pc(int m){return __builtin_popcount(m);}
inline int lo(int m){return __builtin_ctz(m);}
U encode(const A&p){
    U k=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
        if((N[p[i]]>>p[j])&1)k|=U(1)<<ix[i][j];
    return k;
}
// Canonical abstract-graph key, independent of the triangulation labeling.
U canon(A c){
    A p={};
    for(int i=0;i<n;i++)p[i]=i;
    for(;;){
        U sig[11]={};
        for(int i=0;i<n;i++){
            sig[i]=U(c[i])<<48;
            for(int a=N[i];a;a&=a-1)sig[i]+=U(1)<<(4*c[lo(a)]);
        }
        sort(p.begin(),p.begin()+n,[&](int a,int b){return sig[a]<sig[b];});
        int h=0;A d={};
        for(int j=0;j<n;j++){
            if(j && sig[p[j]]!=sig[p[j-1]])h++;
            d[p[j]]=h;
        }
        if(h+1==n)return encode(p);
        if(c==d){
            int sz[11]={},cell=-1;
            for(int j=0;j<n;j++)sz[c[j]]++;
            for(int j=0;j<=h;j++)if(sz[j]>1 && (cell<0||sz[j]<sz[cell]))cell=j;
            U best=~U(0);int done=0;
            for(int j=0;j<n;j++)if(c[j]==cell){
                bool twin=false;
                for(int a=done;a;a&=a-1){
                    int v=lo(a);
                    if(((N[j]^N[v])&~((1<<v)|(1<<j)))==0){twin=true;break;}
                }
                if(!twin){A e=c;e[j]=h+1;best=min(best,canon(e));}
                done|=1<<j;
            }
            return best;
        }
        c=d;
    }
}
void finish(){
    int high[11],nh=0;
    for(int i=0;i<n;i++)if(pc(N[i])>=4)high[nh++]=i;
    if(nh<2)return;
    for(int w=1;w<W;w++){
        U x=stars[0][w];
        for(int j=1;x&&j<n;j++)x&=stars[j][w];
        if(x)return;
    }
    int reach=1;
    for(;;){
        int z=reach;
        for(int a=reach;a;a&=a-1)z|=N[lo(a)];
        if(z==reach)break;
        reach=z;
    }
    if(reach!=full)return;
    A id={};for(int i=0;i<n;i++)id[i]=i;
    if(!tested.insert(encode(id)).second)return;
    bool any=false;
    for(int w=0;w<W;w++){
        U x=~U(0);
        for(int j=0;x&&j<n;j++)if(pc(N[j])<4)x&=rows[N[j]][w];
        lowbits[w]=x; any|=bool(x);
    }
    if(!any)return;
    bool one[11]={},two[11][11]={};
    for(int i=0;i<nh;i++){
        U *p=rows[N[high[i]]];
        for(int w=0;w<W;w++)if(lowbits[w]&p[w]){one[i]=true;break;}
    }
    bool mark=false;
    for(int i=0;i<nh&&!mark;i++)for(int j=0;j<i&&!mark;j++)if(one[i]&&one[j]){
        U *p=rows[N[high[i]]],*q=rows[N[high[j]]];
        for(int w=0;w<W;w++)if(lowbits[w]&p[w]&q[w]){two[i][j]=true;break;}
        if(!two[i][j])mark=true;
    }
    for(int i=0;i<nh&&!mark;i++)for(int j=0;j<i&&!mark;j++)for(int k=0;k<j&&!mark;k++)
        if(two[i][j]&&two[i][k]&&two[j][k]){
            U *p=rows[N[high[i]]],*q=rows[N[high[j]]],*r=rows[N[high[k]]];
            bool pass=false;
            for(int w=0;w<W;w++)if(lowbits[w]&p[w]&q[w]&r[w]){pass=true;break;}
            if(!pass)mark=true;
        }
    if(mark){A c={};for(int i=0;i<n;i++)c[i]=pc(N[i]);results.insert(canon(c));}
}
void rec(int i,U first){
    if(i==n){if(!first)finish();return;}
    if(first && i>=n-5 && i<=n-2){
        U x=first;
        for(int j=i;x&&j<n;j++){int v=ord[j];x&=sure[i][v][N[v]];}
        if(x)return; // A single orbit passes EVERY remaining edge choice.
    }
    int v=ord[i],prev=N[v],f=fwd[i];
    for(int s=f;;s=(s-1)&f){
        int m=prev|s;
        if(pc(m)>=2){
            N[v]=m;
            for(int a=s;a;a&=a-1)N[lo(a)]|=1<<v;
            stars[i]=rows[m];rec(i+1,first&rows[m][0]);
            for(int a=s;a;a&=a-1)N[lo(a)]^=1<<v;
            N[v]=prev;
        }
        if(!s)break;
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);W=atoi(argv[2]);int start=atoi(argv[3]),stop=atoi(argv[4]);
    full=(1<<n)-1;int h=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)ix[i][j]=h++;
    tab.resize((1<<n)*size_t(W));lowbits.resize(W);
    ifstream in("s"+to_string(n),ios::binary);
    if(!in.read((char*)tab.data(),tab.size()*8))return 3;
    for(int i=0;i<=full;i++)rows[i]=tab.data()+size_t(i)*W;
    ifstream tr("t"+to_string(n));
    for(int t=0;t<stop;t++){
        for(int i=0;i<n;i++)if(!(tr>>T[i]))return 4;
        if(t<start)continue;
        int left=full;
        for(int i=0;i<n;i++){
            int v=-1,sc=999;
            for(int a=left;a;a&=a-1){
                int j=lo(a),s=3*pc(T[j])+pc(T[j]&left);
                if(s<sc){sc=s;v=j;}
            }
            if(i>=n-5 && i<=n-2)for(int a=left;a;a&=a-1){
                int j=lo(a),p=T[j]&~left,f=T[j]&left;
                for(int b=p;;b=(b-1)&p){
                    U x=~U(0);
                    for(int s=f;;s=(s-1)&f){
                        if(pc(s|b)>=2)x&=rows[s|b][0];
                        if(!s)break;
                    }
                    sure[i][j][b]=x;if(!b)break;
                }
            }
            left^=1<<v;ord[i]=v;fwd[i]=T[v]&left;
        }
        rec(0,~U(0));
    }
    for(U k:results)cout<<k<<"\n";
}
'''
(work/"c.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-mpopcnt","-std=c++17","c.cpp","-o","c"],cwd=work,check=True)
for n,ts in sphere_lists():
    W=starfile(n)
    (work/f"t{n}").write_text("".join(" ".join(map(str,row))+"\n" for row in ts))
    got=set(); end=0; chunk=len(ts) if n<11 else 24
    while end<len(ts) and time.monotonic()-start_time<259:
        e=min(len(ts),end+chunk)
        ans=subprocess.check_output(["./c",str(n),str(W),str(end),str(e)],cwd=work)
        got.update(map(int,ans.split()))
        end=e
        if n==11 and end%192==0:
            print("order 11 prefix",end,"cores",len(got),"elapsed",round(time.monotonic()-start_time),flush=True)
    b=(n*(n-1)//2+7)//8
    block=b"".join(k.to_bytes(b,"little") for k in sorted(got))
    print("order",n,"hosts",end,"of",len(ts),"abstract marked cores",len(got),
          "elapsed",round(time.monotonic()-start_time,1),"catalog zlib+b85, fixed-width little-endian row-major pair bits:",
          base64.b85encode(zlib.compress(block,9)).decode(),flush=True)
```
