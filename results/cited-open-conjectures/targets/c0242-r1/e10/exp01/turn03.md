```python
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from collections import Counter
import subprocess, shutil, time
import numpy as np
from sympy import primerange

# Join reflected pairs without requiring equality: (x+y-1,x-y) ranges over
# (+1,0), (-1,0), (0,+1), (0,-1). The two ternary supports are complementary.
cpp = r'''
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
using u=uint32_t;
using w=uint64_t;
u p,bias,pp;
u red(u x){return x-((((x+bias)&0x80008000u)>>15)*p);}
u add(u a,u b){return red(a+b);}
u sub(u a,u b){return red(a+pp-b);}
u pack(u a,u b){return a+(b<<16);}
struct Sums {
    std::vector<u> v,d;
    Sums(const std::vector<u>& c,int start,int h):v(1u<<h),d(1u<<h){
        for(u i=1;i<v.size();i++){
            v[i]=add(v[i&(i-1)],c[start+__builtin_ctz(i)]);
            d[i]=add(v[i],v[i]);
        }
    }
};
struct Entry{u key,word;int next;};
struct Table {
    std::vector<int> head;
    std::vector<Entry> e;
    int h;u mask;
    u slot(u k)const {
        k^=k>>16; k*=0x7feb352du; k^=k>>15;
        return k&mask;
    }
    Table(const std::vector<u>& c,int start,int H):h(H){
        Sums s(c,start,h);
        u cnt=1;for(int j=0;j<h;j++)cnt*=3;
        u cap=1;while(cap<cnt)cap*=2;
        head.assign(cap,-1);mask=cap-1;e.reserve(cnt);
        for(u o=0;o<s.v.size();o++)for(u pos=o;;pos=(pos-1)&o){
            u k=sub(s.d[pos],s.v[o]),i=slot(k);
            int next=head[i];head[i]=(int)e.size();
            e.push_back({k,(o<<h)|pos,next});
            if(!pos)break;
        }
    }
};
struct Tmp{u pos;int next;};
int main(){
    int q,nt;if(scanf("%u%d%d",&p,&q,&nt)!=3)return 1;
    if(q>30 || p>=16384)return 2;
    pp=p*65537u;bias=(32768u-p)*65537u;
    std::vector<u> a(q),b(q);
    for(int j=0;j<q;j++){
        u x,y,z,t;scanf("%u%u%u%u",&x,&y,&z,&t);
        a[j]=pack(x,y);b[j]=pack(z,t);
    }
    int r=std::min(14,(q+1)/2),l=q-r;
    u lm=(1u<<l)-1,rm=(1u<<r)-1;
    Sums A(a,0,l),B(b,0,l);
    Table at(a,l,r),bt(b,l,r);
    std::vector<int> head(rm+1,-1);
    std::vector<u> touched;
    std::vector<Tmp> temp;
    for(int it=0;it<nt;it++){
        u x,y,z,t;scanf("%u%u%u%u",&x,&y,&z,&t);
        u sa=pack(x,y),sb=pack(z,t);
        std::vector<w> out;
        for(u o=0;o<=lm;o++){
            u base=add(sa,A.v[o]);
            for(u pos=o;;pos=(pos-1)&o){
                u k=sub(base,A.d[pos]);
                for(int i=at.head[at.slot(k)];i>=0;i=at.e[i].next){
                    auto &v=at.e[i];if(v.key!=k)continue;
                    u occ=v.word>>r;
                    if(head[occ]<0)touched.push_back(occ);
                    int next=head[occ];head[occ]=(int)temp.size();
                    temp.push_back({pos|((v.word&rm)<<l),next});
                }
                if(!pos)break;
            }
            if(temp.empty())continue;
            u co=lm^o;
            base=add(sb,B.v[co]);
            for(u pos=co;;pos=(pos-1)&co){
                u k=sub(base,B.d[pos]);
                for(int i=bt.head[bt.slot(k)];i>=0;i=bt.e[i].next){
                    auto &v=bt.e[i];if(v.key!=k)continue;
                    u occ=v.word>>r, anti=pos|((v.word&rm)<<l);
                    u neg=(co|(occ<<l))^anti;
                    for(int j=head[rm^occ];j>=0;j=temp[j].next){
                        u sym=temp[j].pos;
                        out.push_back((w(sym|neg)<<q)|(sym|anti));
                    }
                }
                if(!pos)break;
            }
            for(u i:touched)head[i]=-1;
            touched.clear();temp.clear();
        }
        printf("%zu",out.size());
        for(w v:out)printf(" %llu",(unsigned long long)v);
        puts("");
    }
}
'''

def I(a,b):
    return ((1 << (b-a+1))-1) << a if a <= b else 0

def positions(x):
    while x:
        bit=x & -x
        yield bit.bit_length()-1
        x ^= bit

def sup(n,p):
    a,r=divmod(n-3,p)
    return sum(I(j*p,j*p+r+3) for j in range(a+1))

def B(N,T):
    q=Fraction(T,N-T+1)
    return q/(1-q*q)+2*q*(1+q*q)/((N-2*T)*(1-q*q)**2)

def init(n):
    m=n-3
    e=[1]
    for i in range(1,m+1):
        e.append(-e[-1]*(m-i+1)//i)
    w=n-7993+1
    end=(1<<w)-1
    alt=sum(1<<j for j in range(1,w,2))
    cen=I(4001,n-4001)
    K=end|(end<<7993)|cen
    ends=[0,alt|(alt<<7993)]
    if n==8247:
        ends.append(end<<7993)
    states=[x|c for x in ends for c in (0,cen)]
    ps={p:sup(n,p) for p in map(int,primerange(3001,m+1))
        if m//p in (1,2) and m%p+3<p and p<(7993 if m//p==1 else 4001)}
    N=n if n%2 else n-1
    T=max(t for t in range(N//2+1) if B(N,t)<1)
    return dict(n=n,E=e,K=K,states=states,ps=ps,N=N,T=T)

def step(row,p,exe):
    n,E,K,states,N,T=(row[k] for k in ("n","E","K","states","N","T"))
    S=row["ps"].pop(p)
    free=S&~K
    left=[k for k in positions(free) if 2*k<n]
    order=left+[n-k for k in left]
    assert sum(1<<k for k in order)==free and len(order)<=60
    ep=(-1)**(n-3)
    C=np.zeros((n+1,4),dtype=np.int64)
    c=np.fromiter((x%p for x in E),np.int64,count=len(E))
    for j in range(4):
        C[j:j+len(c),j]=c
    ix=np.asarray(left,dtype=np.intp)
    assert np.array_equal(C[n-ix],ep*C[ix,::-1]%p)
    A=(C[ix,:2]+ep*C[ix,3:1:-1])%p
    D=(C[ix,:2]-ep*C[ix,3:1:-1])%p
    ac=A.sum(axis=0)%p
    planes=[[int.from_bytes(np.packbits((C[:,s]>>j)&1,bitorder="little").tobytes(),"little")
             for j in range(p.bit_length())] for s in range(4)]
    def residues(x):
        return tuple(sum((x&b).bit_count()<<j for j,b in enumerate(bs))%p for bs in planes)
    def target(x):
        a,b,c,d=residues(x)
        return ((-a-ep*d-int(ac[0]))%p,(-b-ep*c-int(ac[1]))%p,
                (-a+ep*d)%p,(-b+ep*c)%p)
    ts=[target(x) for x in states]
    keys=list(dict.fromkeys(ts))
    inp=[(p,len(left),len(keys)),*np.concatenate((A,D),axis=1),*keys]
    raw=subprocess.run([exe],input="\n".join(" ".join(map(str,v)) for v in inp)+"\n",
                       text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(raw)==len(keys)
    ext={}
    for t,line in zip(keys,raw):
        cnt,*words=map(int,line.split())
        assert len(words)==cnt
        ext[t]=[sum(1<<order[j] for j in positions(v)) for v in words]
    out=[x|z for x,t in zip(states,ts) for z in ext[t]]
    assert len(set(out))==len(out) and all(residues(x)==(0,0,0,0) for x in out)
    if len(order)<=8 and len(states)<=12:
        brute={x|sum(1<<order[j] for j in positions(v))
               for x in states for v in range(1<<len(order))}
        assert set(out)=={x for x in brute if residues(x)==(0,0,0,0)}
    K|=S
    core=I(T+1,N-T-1)
    live=[]
    closed=Counter()
    for x in out:
        if K&core!=core or x&core not in (0,core):
            live.append(x)
            continue
        bit=int(bool(x&core))
        bad=I(0,N)&(~K | (x if bit==0 else ~x))
        right=bad&I(N//2+1,N)
        t=max((bad&I(0,N//2)).bit_length()-1,
              N-(right&-right).bit_length()+1 if right else -1)
        assert t<0 or B(N,t)<1
        closed[bit,t,str(B(N,t)) if t>=0 else "constant"]+=1
    row.update(K=K,states=live)
    if len(order)>=44 or len(out)!=len(states) or closed:
        print(n,p,"free",len(order),"parents",len(states),"matches",len(out),
              "closures",dict(closed),flush=True)

def checkpoint(row):
    n,K,st=row["n"],row["K"],row["states"]
    starts=list(positions(K&~(K<<1)))
    ends=list(positions(K&~(K>>1)))
    blocks=list(zip(starts,ends))
    def code(x,a,b):
        w=b-a+1;m=(1<<w)-1;v=(x>>a)&m
        even=((1<<(w+(w%2)))-1)//3&m
        return ("0" if not v else "1" if v==m else "alt0" if v==m^even
                else "alt1" if v==even else hex(v))
    print("checkpoint",n,blocks,[tuple(code(x,a,b) for a,b in blocks) for x in st[:8]],
          "of",len(st),flush=True)

with TemporaryDirectory(prefix="degree-fold-") as tmp:
    src=Path(tmp)/"join.cpp"; exe=str(Path(tmp)/"join")
    src.write_text(cpp)
    compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert compiler,"C++ compiler unavailable"
    subprocess.run([compiler,"-std=c++17","-O3",str(src),"-o",exe],check=True)
    rows=[init(n) for n in (8240,8246,8247)]
    start=time.monotonic()
    while any(row["states"] and row["ps"] for row in rows):
        for row in rows:
            ps,K=row["ps"],row["K"]
            if not ps or not row["states"]:
                continue
            p=min(ps,key=lambda p:((ps[p]&~K).bit_count(),-p))
            step(row,p,exe)
        if all(not r["states"] or len(r["states"])<=6 for r in rows):
            if time.monotonic()-start>210:
                print("clean time checkpoint",flush=True)
                break
    for row in rows:
        checkpoint(row)
```
