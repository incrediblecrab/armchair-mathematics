```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import tempfile, subprocess, base64, zlib, time
import numpy as np

start=time.monotonic()
work=Path(tempfile.mkdtemp(prefix="fill-census-",dir=".")).resolve()

def rotations(n,F):
    R=[{} for _ in range(n)]
    for a,b,c in F:
        R[a][b]=c; R[b][c]=a; R[c][a]=b
    return R

def sphere_key(n,R):
    prof=[(len(ns),tuple(sorted(len(R[j]) for j in ns))) for ns in R]
    m=min(prof); roots=[v for v in range(n) if prof[v]==m]
    m2=min(prof[j] for i in roots for j in R[i])
    inv=[{b:a for a,b in ns.items()} for ns in R]
    best=None
    for i in roots:
        for j in R[i]:
            if prof[j]!=m2: continue
            for rot in (R,inv):
                q=[i]; num={i:0}; first={i:j}; s=[]
                for v in q:
                    a=u=first[v]; s.append(len(rot[v]))
                    while True:
                        if u not in num:
                            num[u]=len(q); q.append(u); first[u]=v
                        s.append(num[u]); u=rot[v][u]
                        if u==a: break
                key=bytes(s)
                if best is None or key<best: best=key
    return best

def cyc(a,b,c): return min((a,b,c),(b,c,a),(c,a,b))

def sphere_lists():
    old=[{(0,1,2),(0,3,1),(0,2,3),(1,3,2)}]
    for n in range(4,12):
        assert len(old)=={4:1,5:1,6:2,7:5,8:14,9:50,10:233,11:1249}[n]
        yield n,[tuple(sum(1<<j for j in ns) for ns in rotations(n,F)) for F in old]
        if n==11: return
        new={}
        for F in old:
            R=rotations(n,F)
            for x in range(n):
                r=[min(R[x])]
                while len(r)<len(R[x]): r.append(R[x][r[-1]])
                for i,j in combinations(range(len(r)),2):
                    a,b=r[i],r[j]; H=F.copy()
                    for h in range(i,j):
                        H.remove(cyc(x,r[h],r[h+1])); H.add(cyc(n,r[h],r[h+1]))
                    H.add(cyc(x,a,n)); H.add(cyc(x,n,b))
                    key=sphere_key(n+1,rotations(n+1,H))
                    if key not in new: new[key]=H
        old=[new[k] for k in sorted(new)]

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
    with (work/"s").open("wb") as out:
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
#include <map>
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
set<U> neg;
map<U,pair<int,int>> marked;
inline int pc(int m){return __builtin_popcount(m);}
inline int lo(int m){return __builtin_ctz(m);}
U encode(const A&p){
    U k=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
        if((N[p[i]]>>p[j])&1)k|=U(1)<<ix[i][j];
    return k;
}
U canon(A c){
    A p={};
    for(int i=0;i<n;i++)p[i]=i;
    for(;;){
        U sig[11]={};
        for(int i=0;i<n;i++){
            sig[i]=U(c[i])<<48;
            for(int a=N[i];a;a&=a-1)sig[i]+=U(1)<<(4*c[__builtin_ctz(a)]);
        }
        sort(p.begin(),p.begin()+n,[&](int a,int b){return sig[a]<sig[b];});
        int h=0;A d={};
        for(int j=0;j<n;j++){if(j && sig[p[j]]!=sig[p[j-1]])h++;d[p[j]]=h;}
        if(h+1==n)return encode(p);
        if(c==d){
            int sz[11]={},cell=-1;
            for(int j=0;j<n;j++)sz[c[j]]++;
            for(int j=0;j<=h;j++)if(sz[j]>1 && (cell<0||sz[j]<sz[cell]))cell=j;
            U best=~U(0);int done=0;
            for(int j=0;j<n;j++)if(c[j]==cell){
                bool twin=false;
                for(int a=done;a;a&=a-1){int v=lo(a);if(((N[j]^N[v])&~((1<<v)|(1<<j)))==0){twin=true;break;}}
                if(!twin){A e=c;e[j]=h+1;best=min(best,canon(e));}
                done|=1<<j;
            }
            return best;
        }
        c=d;
    }
}
void finish(){
    for(int w=1;w<W;w++){
        U x=stars[0][w];
        for(int j=1;x&&j<n;j++)x&=stars[j][w];
        if(x)return;
    }
    int reach=1;
    for(;;){int z=reach;for(int a=reach;a;a&=a-1)z|=N[lo(a)];if(z==reach)break;reach=z;}
    if(reach!=full)return;
    A id={};for(int i=0;i<n;i++)id[i]=i;
    if(!tested.insert(encode(id)).second)return;
    A c={};for(int i=0;i<n;i++)c[i]=pc(N[i]);
    U key=canon(c);
    if(!neg.insert(key).second)return;
    int high[11],nh=0;
    for(int i=0;i<n;i++)if(pc(N[i])>=4)high[nh++]=i;
    if(nh<2)return;
    bool any=false;
    for(int w=0;w<W;w++){
        U x=~U(0);
        for(int j=0;x&&j<n;j++)if(pc(N[j])<4)x&=rows[N[j]][w];
        lowbits[w]=x; any|=bool(x);
    }
    if(!any)return;
    bool one[11]={},two[11][11]={};int m2=0,m3=0;
    for(int i=0;i<nh;i++){
        U *p=rows[N[high[i]]];
        for(int w=0;w<W;w++)if(lowbits[w]&p[w]){one[i]=true;break;}
    }
    for(int i=0;i<nh;i++)for(int j=0;j<i;j++)if(one[i]&&one[j]){
        U *p=rows[N[high[i]]],*q=rows[N[high[j]]];
        for(int w=0;w<W;w++)if(lowbits[w]&p[w]&q[w]){two[i][j]=true;break;}
        m2+=!two[i][j];
    }
    for(int i=0;i<nh;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
        if(two[i][j]&&two[i][k]&&two[j][k]){
            U *p=rows[N[high[i]]],*q=rows[N[high[j]]],*r=rows[N[high[k]]];
            bool pass=false;
            for(int w=0;w<W;w++)if(lowbits[w]&p[w]&q[w]&r[w]){pass=true;break;}
            m3+=!pass;
        }
    if(m2||m3)marked[key]={m2,m3};
}
void rec(int i,U first){
    if(i==n){if(!first)finish();return;}
    if(first && i>=n-5 && i<=n-2){
        U x=first;
        for(int j=i;x&&j<n;j++){int v=ord[j];x&=sure[i][v][N[v]];}
        if(x)return;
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
void checkN(){
    U x=~U(0);
    for(int i=0;i<n;i++){stars[i]=rows[N[i]];x&=stars[i][0];}
    if(!x)finish();
}
int main(int argc,char**argv){
    n=atoi(argv[1]);W=atoi(argv[2]);int start=atoi(argv[3]),stop=atoi(argv[4]);
    full=(1<<n)-1;int h=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)ix[i][j]=h++;
    tab.resize((1<<n)*size_t(W));lowbits.resize(W);
    ifstream in("s",ios::binary);if(!in.read((char*)tab.data(),tab.size()*8))return 3;
    for(int i=0;i<=full;i++)rows[i]=tab.data()+size_t(i)*W;
    ifstream tr("t");
    for(int t=0;t<stop;t++){
        for(int i=0;i<n;i++)if(!(tr>>T[i]))return 4;
        if(t<start)continue;
        int left=full;
        for(int i=0;i<n;i++){
            int v=-1,sc=999;
            for(int a=left;a;a&=a-1){int j=lo(a),s=3*pc(T[j])+pc(T[j]&left);if(s<sc){sc=s;v=j;}}
            if(i>=n-5 && i<=n-2)for(int a=left;a;a&=a-1){
                int j=lo(a),p=T[j]&~left,f=T[j]&left;
                for(int b=p;;b=(b-1)&p){
                    U x=~U(0);
                    for(int s=f;;s=(s-1)&f){if(pc(s|b)>=2)x&=rows[s|b][0];if(!s)break;}
                    sure[i][j][b]=x;if(!b)break;
                }
            }
            left^=1<<v;ord[i]=v;fwd[i]=T[v]&left;
        }
        rec(0,~U(0));
    }
    ifstream ext("extension");
    while(ext>>N[0]){
        for(int i=1;i<n;i++)if(!(ext>>N[i]))return 5;
        checkN();
    }
    for(U k:neg){auto it=marked.find(k);auto m=it==marked.end()?make_pair(0,0):it->second;
        cout<<k<<" "<<m.first<<" "<<m.second<<"\n";}
}
'''
(work/"c.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-mpopcnt","-std=c++17","c.cpp","-o","c"],cwd=work,check=True)
prefix=b"""c-ke<!Ef4D90za=HpSR9CISgURM~Fo5=1LQS(Q#cJiA^78LPa6wKSV1n<2JNQ<P2Vp*z`*X$)givLzGjFqtTtTGRtc)M!TsE$v25>!GT0+@Xj40XyxmM>&1;eP2EOe($yWYVO7_NM6x$Z@ofdYV~0HKcqZHL>cY7ZEOo1r_R5?40OR={Si0Na4y=z4P9Gq_3)-@-gRK2)a5s5BS^JpLt0~k3#K)@5mX{oe(RqgPqLLZNl3hTFCQlm<WNn`6G)V<jKD#-Gf#L$d=f%k0^0RFF$tIo1i`6Yeu+Ti0Ld&7OkF={ZxFoP1f2~+f=je|grTc&C4vc5#GN&Aoj&F}WC#ma#b_<$)r{p<EfgGsX{xwW3mK}TEw6_RwBWYC4KcPYwogOdH-{7Ai28(7)L}Q#wd@hB1xGxeKya;8&W4RKt|uXLk7GWQZ1Sfu1Jn2&Hf}oT;aq0QT6L{ie*!_iQd9nf)rV;wrhWM6gl|gU&Oe*R80lm>#i%l!dHjSy#J@M+USt`gX<ev8*!y!YSj6~3edNC=qKi)U`-|+Z_vswYk@KcG^)BaM9O$WA9AeP-=RSb2Bgji7z^rlT*RGj*$T^X!+I`4P4!lou1I~@?sofI}J%HUa&Syy73;xTh9+zgLm-)bl17$s_lF~x*r!hxKq_O$KOm&vc?}GiCX)i)FlSk=w8fW*1X(`_T<(Fwp&x;T_uw~ACc_m0ORp#U>K(4JhpXcNv51e7n|FZ|noaQF!L2}o=j$TnbTJ{DbEAC=QU}W3r-x4hFr`}%?Bsb87Xed6yizJftkuV-BP)5(`{~^>JJyaM9ew3m2hr+oT4+9ymB={o%T6rn>0-HAdui&$(21KE1_uLvNf)yqAyI2OFv}4aj1wEf_RV2%EZIAy=rt3KS*ZT{P^rO`otvIb3w`0{}dPJ=#2QsqzTG3A^_S36N;|nEO&+hTBO0cus*Cm`S9J`I%L6qgQ)}1Jyw|M)GsmGJlS=ny^n?Ea`ll2h=G}wi_gNB*RSs4c%7o3$Xy`$$Lo<ke_dKaTNaq-DVrsq9=+xqxsV2jEOHA!#S@=)_pfpBK{85ZFky0L<z1w~Fi82{%3A4w^8<D35h{Y*fG"""
def unpack(s,b):
    d=zlib.decompress(base64.b85decode(s))
    assert len(d)%b==0
    return [int.from_bytes(d[i:i+b],"little") for i in range(0,len(d),b)]
pre=unpack(prefix,7)
assert len(pre)==140

def nb(n,key):
    r=[0]*n
    for h,(i,j) in enumerate(combinations(range(n),2)):
        if key>>h&1: r[i]|=1<<j; r[j]|=1<<i
    return r

prev=[]
for n,ts in sphere_lists():
    W=starfile(n)
    (work/"t").write_text(''.join(' '.join(map(str,row))+'\n' for row in ts))
    with (work/"extension").open("w") as out:
        # Removing a leaf from a globally uncolorable graph leaves a globally
        # uncolorable graph: any valid map extends by a fresh color if needed.
        for k in prev:
            r=nb(n-1,k)
            for v in range(n-1):
                r[v]|=1<<(n-1); print(*r,1<<v,file=out); r[v]^=1<<(n-1)
        if n==11:
            for k in pre: print(*nb(n,k),file=out)
    begin=840 if n==11 else 0
    records={}
    for b in range(begin,len(ts),64):
        e=min(b+64,len(ts))
        ans=subprocess.check_output(["./c",str(n),str(W),str(b),str(e)],cwd=work)
        for line in ans.splitlines():
            k,a,b2=map(int,line.split()); records[k]=(a,b2)
        if n==11: print("suffix completed through host",e,"elapsed",round(time.monotonic()-start),flush=True)
    prev=sorted(records)
    selected=sorted(k for k,(a,b) in records.items() if a or b)
    width=(n*(n-1)//2+7)//8
    block=b''.join(k.to_bytes(width,'little') for k in selected)
    print("order",n,"marked graphs",len(selected),"pair/triple markings",
          tuple(sum(x[i] for x in records.values()) for i in (0,1)),
          "marked by min degree",dict(Counter(min(x.bit_count() for x in nb(n,k)) for k in selected)),
          "catalog",base64.b85encode(zlib.compress(block,9)).decode(),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
