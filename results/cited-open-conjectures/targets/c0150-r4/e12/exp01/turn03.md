```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, prod
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import numpy as np

# Self-contained: the catalog, executable, buckets, and tie replay all belong
# to this run. Equal residues necessarily go to the same bucket in both classes.
M = 2**61 - 1
B0, B1 = 0, 128
counts = [1,13,276,5539,97353,970380,6029496,22920535,65490425,148129818,
          247677162,381732770,606763413,543625851]
start_time = time.monotonic()
children = []
spans = [range(0)]
def multisets(rem, lo=0):
    if not rem:
        yield ()
        return
    for s in range(1, rem//2+1):
        for i in range(max(lo, spans[s].start), spans[s].stop):
            for tail in multisets(rem-s, i):
                yield (i,) + tail
    for i in range(max(lo, spans[rem].start), spans[rem].stop):
        yield (i,)

for s in range(1, 15):
    first = len(children)
    children.extend(multisets(s-1))
    spans.append(range(first, len(children)))
assert len(spans[14]) == 32973
ways = [1]+[0]*27
for s in range(1,14):
    prev = ways
    ways = [sum(prev[d-s*j]*comb(len(spans[s])+j-1,j)
                for j in range(d//s+1)) for d in range(28)]
    assert ways[27]-prev[27] == counts[s-1]
assert comb(len(spans[14])+1,2) == counts[-1]
H = {}
for q in (3,9):
    den = [(1-q**j)%M for j in range(1,29)]
    D = prod(den)%M
    assert D
    H[q] = [0]+[pow(x,-1,M) for x in den]
    print(f"D28({q}) mod M = {D}", flush=True)

def rooted(ch, q):
    f = [0,1]
    for i in ch:
        fi, pi = branch(i,q)
        t = [0]*(len(f)+len(fi)-1)
        for k,x in enumerate(f):
            t[k] += x*pi
            for j in range(1,len(fi)):
                t[k+j] -= x*fi[j]
        f = [v%M for v in t]
    return f, sum(v*H[q][j] for j,v in enumerate(f))%M

@cache
def branch(i,q):
    return rooted(children[i],q)

def full_children(s, ids):
    if s == 14:
        i,j = ids
        return children[i]+(j,)
    return ids

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint64_t;
using V=__uint128_t;
using Row=std::array<U,15>;
constexpr U M=(U(1)<<61)-1, LOW=(U(1)<<54)-1, EMPTY=~U(0);
constexpr int NB=128, CAP=16384, SUB=2048;
const U counts[]={1,13,276,5539,97353,970380,6029496,22920535,65490425,
                  148129818,247677162,381732770,606763413,543625851};
uint32_t starts[15];
U h[29], ord, first, last, wrsum, wrxor, rdsum, rdxor, readtotal;
int b0,b1,s,part[28],ids[28],used[NB]{};
std::vector<Row> F;
std::vector<U> P;
std::array<std::array<U,CAP>,NB> buf;
U written[NB]{};
FILE* files[NB]{};
std::map<int,std::set<U>> wanted;
bool replay=false;
void check(bool v,const char* msg){if(!v) throw std::runtime_error(msg);}
template<class T> void readn(FILE* f,T* p,size_t n){
    check(fread(p,sizeof(T),n,f)==n,"short read");
}
inline U red(V x){
    U y=(U(x)&M)+(U(x>>61)&M)+U(x>>122);
    y=(y&M)+(y>>61);
    return y>=M ? y-M : y;
}
inline U sub(U a,U b){return a>=b?a-b:a+M-b;}
template<int S> inline U dot(const Row& f,const U* w){
    V t=0;
    #pragma GCC unroll 16
    for(int k=1;k<=S;++k)t+=V(f[k])*w[k];
    return red(t);
}
void flush(int b){
    int n=used[b];
    check(fwrite(buf[b].data(),sizeof(U),n,files[b])==size_t(n),"short write");
    written[b]+=n; used[b]=0;
}
inline void put(U z,U rank){
    int b=z>>54;
    if(b<b0 || b>=b1)return;
    wrsum+=z; wrxor^=z;
    buf[b][used[b]++]=((z&LOW)<<10)|(rank>>21);
    if(used[b]==CAP)flush(b);
}
void show(const char* type,U rank,U z,int d,int j){
    printf("%s %d %llu %llu",type,s,(unsigned long long)rank,(unsigned long long)z);
    for(int a=0;a<d;++a)printf(" %d",ids[a]);
    printf(" %d\n",j);
}
bool relevant(U a,U b){
    if(a==b)return false;
    auto it=wanted.lower_bound(int(a>>21));
    return it!=wanted.end() && it->first<=int((b-1)>>21);
}
template<int S> void emit(int a,int b,const U* w,int d){
    U base=ord; ord+=b-a;
    if(!replay){
        for(int j=a;j<b;++j) put(dot<S>(F[j],w),base+(j-a));
        if(base==first)show("AUDIT",base,dot<S>(F[a],w),d,a);
        if(ord==last && ord-1!=first)show("AUDIT",ord-1,dot<S>(F[b-1],w),d,b-1);
    }else if(relevant(base,ord)){
        for(int j=a;j<b;++j){
            U rank=base+j-a;
            auto it=wanted.find(int(rank>>21));
            if(it==wanted.end())continue;
            U z=dot<S>(F[j],w);
            if(it->second.count(z))show("MATCH",rank,z,d,j);
        }
    }
}
template<int S> void assign(int d,int n,int remaining,const U* g){
    if(d==n){
        int a=d && part[d-1]==S ? ids[d-1] : int(starts[S-1]);
        if(replay && !relevant(ord,ord+starts[S]-a)){ord+=starts[S]-a;return;}
        U w[15];
        for(int j=1;j<=S;++j)w[j]=sub(red(V(g[0])*h[j]),g[j]);
        emit<S>(a,starts[S],w,d);
        return;
    }
    int t=part[d],a=d && part[d-1]==t ? ids[d-1] : int(starts[t-1]);
    U next[28];
    for(int i=a;i<int(starts[t]);++i){
        ids[d]=i;
        for(int j=0;j<=remaining-t;++j){
            V v=0;
            for(int k=1;k<=t;++k)v+=V(F[i][k])*g[j+k];
            next[j]=sub(red(V(P[i])*g[j]),red(v));
        }
        assign<S>(d+1,n,remaining-t,next);
    }
}
template<int S> void profiles(int rem,int low,int d){
    if(!rem){assign<S>(0,d,27,h+1);return;}
    for(int k=low;k<=std::min(rem,S);++k){
        if(rem!=k && rem-k<k)continue;
        part[d]=k; profiles<S>(rem-k,k,d+1);
    }
}
void halves(){
    for(int i=starts[13];i<int(starts[14]);++i){
        if(replay && !relevant(ord,ord+starts[14]-i)){ord+=starts[14]-i;continue;}
        ids[0]=i; U w[15];
        for(int j=1;j<=14;++j)w[j]=sub(red(V(P[i])*h[j]),dot<14>(F[i],h+j));
        emit<14>(i,starts[14],w,1);
    }
}
void enumerate(){
    ord=0;
    for(s=1;s<=14;++s){
        first=ord; last=first+counts[s-1];
        if(replay && !relevant(first,last)){ord=last;continue;}
        #define CASE(k) case k: profiles<k>(27-k,1,0); break;
        switch(s){
            CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7)
            CASE(8) CASE(9) CASE(10) CASE(11) CASE(12) CASE(13)
            case 14: halves();break;
        }
        check(ord==last,"class count mismatch");
        if(!replay)printf("CLASS %d %llu\n",s,(unsigned long long)(ord-first));
    }
}
void scan(int b){
    const size_t n=written[b];
    std::vector<U> a(n),v(n);
    auto name=std::to_string(b);
    FILE* f=fopen(name.c_str(),"rb");check(f,"bucket read open");
    readn(f,a.data(),n);check(fgetc(f)==EOF && !ferror(f),"bucket length");fclose(f);
    check(remove(name.c_str())==0,"bucket unlink");
    std::array<size_t,SUB+1> edge{};
    for(U x:a)++edge[1+(x>>53)];
    for(int k=0;k<SUB;++k)edge[k+1]+=edge[k];
    auto pos=edge;
    std::array<std::array<U,8>,SUB> line;
    std::array<int,SUB> fill{};
    for(U x:a){
        int k=x>>53; line[k][fill[k]++]=x;
        if(fill[k]==8){
            memcpy(v.data()+pos[k],line[k].data(),64);pos[k]+=8;fill[k]=0;
        }
    }
    for(int k=0;k<SUB;++k){
        if(fill[k])memcpy(v.data()+pos[k],line[k].data(),8*fill[k]);
        check(pos[k]+fill[k]==edge[k+1],"radix count");
    }
    std::vector<U> table;
    for(int k=0;k<SUB;++k){
        size_t cap=1,m=edge[k+1]-edge[k];
        while(cap<2*m)cap*=2;
        table.assign(cap,EMPTY);
        for(size_t j=edge[k];j<edge[k+1];++j){
            U x=v[j], low=x>>10, z=(U(b)<<54)|low;
            rdsum+=z; rdxor^=z;
            size_t slot=low&(cap-1);
            while(table[slot]!=EMPTY && (table[slot]>>10)!=low)slot=(slot+1)&(cap-1);
            if(table[slot]==EMPTY)table[slot]=x;
            else{
                int t1=table[slot]&1023,t2=x&1023;
                wanted[t1].insert(z);wanted[t2].insert(z);
                printf("DUP %llu %d %d\n",(unsigned long long)z,t1,t2);
            }
        }
    }
    readtotal+=n;
}
int main(int argc,char** argv){
    check(argc==3,"bucket range missing");
    b0=atoi(argv[1]);b1=atoi(argv[2]);check(0<=b0 && b0<b1 && b1<=NB,"bucket range");
    setvbuf(stdout,nullptr,_IOLBF,0);
    FILE* f=fopen("table","rb");check(f,"table open");
    readn(f,starts,15);readn(f,h,29);P.resize(starts[14]);F.resize(starts[14]);
    static_assert(sizeof(Row)==15*sizeof(U));
    readn(f,P.data(),P.size());readn(f,F.data(),F.size());fclose(f);
    for(int b=b0;b<b1;++b){
        files[b]=fopen(std::to_string(b).c_str(),"wb");check(files[b],"bucket open");
        setvbuf(files[b],nullptr,_IONBF,0);
    }
    enumerate();
    U nw=0;
    for(int b=b0;b<b1;++b){flush(b);check(fclose(files[b])==0,"bucket close");nw+=written[b];}
    if(b0==0 && b1==NB)check(nw==2023443032,"pooled write count");
    printf("WRITTEN %llu\n",(unsigned long long)nw);
    for(int b=b0;b<b1;++b){
        scan(b);
        if((b+1)%8==0 || b+1==b1)
            printf("CHECKED_BUCKETS %d %d ROWS %llu\n",b0,b+1,(unsigned long long)readtotal);
    }
    check(nw==readtotal && wrsum==rdsum && wrxor==rdxor,"pool checksum mismatch");
    printf("POOL %d %d %llu SUM64 %llu XOR %llu\n",b0,b1,(unsigned long long)nw,
           (unsigned long long)rdsum,(unsigned long long)rdxor);
    if(!wanted.empty()){replay=true;enumerate();}
}
'''

hits = defaultdict(list)
extras = Counter()
audit = Counter()
with tempfile.TemporaryDirectory(prefix="ps28-", dir=".") as td:
    work = Path(td).resolve()
    free = shutil.disk_usage(work).free
    while B1>B0 and (B1-B0)*8*sum(counts)*1.05/128 + 2**30 > free:
        B1 -= 1
    assert B1>B0, "Insufficient space for even one residue bucket"
    print("bucket interval [start,end):", B0,B1, "of 128", flush=True)
    subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-march=native","-o","census"],
                   input=src,text=True,cwd=work,check=True)
    dense = np.zeros((len(children),15),dtype=np.uint64)
    pp = np.empty(len(children),dtype=np.uint64)
    for i in range(len(children)):
        f,p = branch(i,3)
        dense[i,:len(f)] = f
        pp[i] = p
    with (work/"table").open("wb") as out:
        for x in (np.array([r.start for r in spans[1:]]+[len(children)],dtype=np.uint32),
                  np.array(H[3],dtype=np.uint64),pp,dense):
            x.tofile(out)
    del pp,dense
    with subprocess.Popen(["./census",str(B0),str(B1)],cwd=work,stdout=subprocess.PIPE,
                          text=True) as proc:
        for line in proc.stdout:
            a = line.split()
            if a[0] in ("AUDIT","MATCH"):
                s,rank,z,*ids = map(int,a[1:])
                ch = full_children(s,tuple(ids))
                f,p = rooted(ch,3)
                assert len(f)==29 and p==z
                if a[0]=="AUDIT":
                    assert rank in (sum(counts[:s-1]),sum(counts[:s])-1)
                    audit[s]+=1
                else:
                    hits[z].append((s,rank,tuple(ids)))
                    print(line.rstrip(),flush=True)
            else:
                if a[0]=="DUP":
                    extras[int(a[1])]+=1
                print(line.rstrip(),"elapsed",round(time.monotonic()-start_time,1),flush=True)
        assert proc.wait()==0
assert all(audit[s]==min(2,counts[s-1]) for s in range(1,15))
assert {z:len(rows)-1 for z,rows in hits.items()}==dict(extras)

@cache
def code(i):
    return "("+"".join(sorted(code(j) for j in children[i]))+")"

def describe(row):
    s,rank,ids = row
    if s==14:
        canon = "B"+"".join(sorted(code(i) for i in ids))
    else:
        canon = "U("+ "".join(sorted(code(i) for i in ids))+")"
    edges=[]
    def visit(ch,parent):
        for i in ch:
            v=len(edges)+1
            edges.append((parent,v))
            visit(children[i],v)
    visit(full_children(s,ids),0)
    assert len(edges)==27
    return canon,edges

# Signed spanning-forest counts, with the root component distinguished.
def forests(ch):
    states = {(1,()):1}
    for i in ch:
        new=Counter()
        for (r,parts),x in states.items():
            for (t,other),y in branch_forests(i).items():
                tail=parts+other
                new[r,tuple(sorted(tail+(t,)))] += x*y
                new[r+t,tuple(sorted(tail))] -= x*y
        states=new
    return states

@cache
def branch_forests(i):
    return forests(children[i])

def histogram(row):
    s,rank,ids=row
    vals=Counter()
    for (r,parts),v in forests(full_children(s,ids)).items():
        vals[tuple(sorted(parts+(r,)))]+=v
    return vals

def exact_difference(a,b):
    hist=histogram(a)
    hist.subtract(histogram(b))
    D=[1]+[0]*378
    for k in range(1,29):
        for j in range(378,k-1,-1):
            D[j]-=D[j-k]
    out=[0]*379
    for parts,v in hist.items():
        if not v:
            continue
        quotient=D.copy()
        for k in parts:
            for j in range(k,379):
                quotient[j]+=quotient[j-k]
        for j,x in enumerate(quotient):
            out[j]+=v*x
    return out

pairs=survivors=counterexamples=0
for z,rows in sorted(hits.items()):
    assert len({r[1] for r in rows})==len(rows)
    at9=[rooted(full_children(s,ids),9)[1] for s,rank,ids in rows]
    print("q3 residue",z,"(rank, q9 residue):",list(zip([r[1] for r in rows],at9)),flush=True)
    for i,j in combinations(range(len(rows)),2):
        pairs+=1
        if at9[i]!=at9[j]:
            continue
        survivors+=1
        c1,e1=describe(rows[i]); c2,e2=describe(rows[j])
        assert c1!=c2
        diff=exact_difference(rows[i],rows[j])
        print("integer cleared difference, degrees 0..378:",diff,flush=True)
        if not any(diff):
            counterexamples+=1
            print("COUNTEREXAMPLE:",c1,e1,c2,e2,flush=True)
print("completed bucket interval", (B0,B1), "of 128; q3 tied pairs",pairs,
      "q9 survivors",survivors,"certified counterexamples",counterexamples,flush=True)
```
