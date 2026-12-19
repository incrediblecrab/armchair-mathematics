```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
import subprocess, tempfile, shutil
from pathlib import Path
import numpy as np
from sympy import factorint, primerange

N = 57
def sq(x):
    return x >= 0 and isqrt(x)**2 == x

@lru_cache(None)
def pf(x):
    return tuple(map(int, factorint(abs(x))))

@lru_cache(None)
def residues(p,m):
    z = np.arange(m,dtype=np.int64)
    u = z*z % m
    s = np.zeros(m,dtype=bool)
    s[u] = True
    v = u[::p]
    return u*u % m,u,v*v % m,v,s

@lru_cache(None)
def image(a,b):
    ds = [1]
    for p in pf(b):
        ds += [p*x for x in ds]
    tests = [(2,256)] + [(p,p*p) for p in sorted(set(pf(b)+pf(a*a-4*b))-{2})]
    keep = []
    for z in ds:
        for D in (z,-z):
            if D<0 and b>0 and (a<=0 or a*a<4*b):
                continue
            for p,m in tests:
                u4,u2,v4,v2,s = residues(p,m)
                e,f,g = D%m,a%m,(b//D)%m
                if not (s[(e*u4+f*u2+g)%m].any() or s[(e+f*v2+g*v4)%m].any()):
                    break
            else:
                keep.append(D)
    return keep

def rank0(A,B):
    for h in (0,-A,-B):
        r,s = [h-z for z in (0,-A,-B) if h!=z]
        a,b = r+s,r*s
        I = image(a,b)
        if len(I)<=4 and len(I)*len(image(-2*a,a*a-4*b))<=4:
            return True
    return False

def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u and y==-v: return None
    k=(3*x*x+2*(A+B)*x+A*B)/(2*y) if x==u else (v-y)/(u-x)
    z=k*k-(A+B)-x-u
    return z,k*(x-z)-y

primes = list(map(int,primerange(3,104)))
qs = {p:{i*i%p for i in range(1,p)} for p in primes}
def full(A,B,n):
    g=0
    for p in primes:
        if A*B*(A-B)%p==0: continue
        cnt=1
        for x in range(p):
            y=x*(x+A)*(x+B)%p
            cnt += 1 if y==0 else 2 if y in qs[p] else 0
        g=gcd(g,cnt)
        if g==n: return True
    return False

four={}; bits=0; j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1: continue
        A,B=b*(d-c),c*(d-b)
        u=(d-b-c)**2
        if u:
            num=(u*u-16*A*B)**2
            den=16*u*(u+4*A)*(u+4*B)
            if num and 4*num!=u*den: continue
        j+=1
        if not rank0(A,B): continue
        G={None,(F(0),F(0)),(F(-A),F(0)),(F(-B),F(0))}
        T=F(b*c),F(b*c*d)
        P=T
        while P not in G:
            G |= {add(P,Q,A,B) for Q in tuple(G)}
            P=add(P,T,A,B)
            assert len(G)<=16
        if not full(A,B,len(G)): continue
        ts=set()
        for P in G-{None}:
            t=(P[0]-b*c)/(b*c*d)
            if t>0 and all(sq(z.numerator) and sq(z.denominator) for z in (1+i*t for i in (b,c,d))):
                ts.add(t)
        four[b,c,d]=sorted(ts)
        bits |= 1<<(j-1)

assert j==499 and len(four)==231
print("Portable quartet data (bit 0 = first torsion candidate, iteration d,b,c):",hex(bits))
print("Nonempty positive lists:",[(k,list(map(str,v))) for k,v in four.items() if v])
banned=[]; scored=[]
for key,ts in four.items():
    for g in range(1,56//key[-1]+1):
        for h in range(57-g*key[-1]):
            S=(h,*(h+g*i for i in key))
            high=0
            for v in ts:
                t=v/g
                n,d=t.numerator,t.denominator
                a,q=d*d-h*n*d,n*d
                hits=tuple(i for i in range(57) if sq(a+q*i))
                assert set(S)<=set(hits)
                high=max(high,len(hits))
                scored.append((len(hits),key,g,h,a,q,hits))
            if high<13: banned.append(S)

print("Positioned exclusions:",len(banned),"finite slopes scored:",len(scored),
      "maximum and example:",max(scored,default=None),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <climits>
using namespace std;
using U=uint64_t;
U forbid4[57][57][57], intervalMask[57][57];
int ord[]={0,12,1,11,2,10,3,9,4,8,5,7,6};
int gap[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54}, pos[13],D;
U counts[3060],positioned[3060],surv=0,total=0,totalpos=0,stamp[3060],deg[600],example;
int keyid[1<<18],minpat=INT_MAX;
vector<int> keys;
vector<short> cache[1<<18];
bool ready[1<<18];
const vector<short>& patterns(int z){
    if(ready[z]) return cache[z];
    ready[z]=true;
    int a[18],n=0;
    for(int u=z;u;u&=u-1) a[n++]=u&-u;
    auto& out=cache[z];
    for(int l=3;l<n;++l) for(int k=2;k<l;++k)
        for(int j=1;j<k;++j) for(int i=0;i<j;++i)
            out.push_back(keyid[a[l]|a[k]|a[j]|a[i]]);
    return out;
}
void record(U mask){
    ++surv; ++total; totalpos+=57-D;
    int distinct=0;
    for(U u=mask;u;u&=u-1){
        int i=__builtin_ctzll(u);
        int z=(mask>>(i+1))&((1<<18)-1);
        for(int id:patterns(z)) if(stamp[id]!=total){
            stamp[id]=total;
            ++counts[id];
            positioned[id]+=57-D;
            ++distinct;
        }
    }
    if(distinct>=600) abort();
    ++deg[distinct];
    if(distinct<minpat){minpat=distinct;example=mask;}
}
void visit(int k,U mask,U banned){
    if(k==13){record(mask);return;}
    int j=ord[k],lo=(j==12?D:0),hi=(j==0?0:D);
    for(int i=0;i<k;++i){
        int l=ord[i];
        if(l<j) lo=max(lo,pos[i]+gap[j-l+1]);
        else hi=min(hi,pos[i]-gap[l-j+1]);
    }
    if(lo>hi) return;
    U choices=intervalMask[lo][hi]&~banned;
    while(choices){
        int z=__builtin_ctzll(choices); U bit=U(1)<<z;
        choices-=bit;
        U nb=banned;
        if(k<12) for(int i=1;i<k;++i) for(int l=0;l<i;++l)
            nb|=forbid4[z][pos[i]][pos[l]];
        pos[k]=z;
        visit(k+1,mask|bit,nb);
    }
}
int main(){
    array<int,4> v;
    while(cin>>v[0]>>v[1]>>v[2]>>v[3]){
        do{forbid4[v[0]][v[1]][v[2]]|=U(1)<<v[3];}
        while(next_permutation(v.begin(),v.end()));
    }
    for(int i=0;i<57;++i) for(int j=i;j<57;++j)
        intervalMask[i][j]=((U(1)<<(j-i+1))-1)<<i;
    for(int z=0;z<(1<<18);++z) if(__builtin_popcount(z)==4){
        keyid[z]=keys.size(); keys.push_back(z);
    }
    for(D=54;D<=56;++D){
        surv=0;visit(0,0,0);
        cout<<"span "<<D<<" normalized "<<surv<<" positioned "<<surv*(57-D)<<endl;
    }
    cout<<"TOTAL "<<total<<" positioned "<<totalpos<<endl;
    if(!total) return 0;
    cout<<"least distinct short patterns "<<minpat<<" witness indices";
    for(int i=0;i<57;++i) if((example>>i)&1) cout<<" "<<i;
    cout<<"\nhistogram (distinct patterns:normalized masks)";
    for(int d=0;d<600;++d) if(deg[d]) cout<<" "<<d<<":"<<deg[d];
    cout<<endl;
    vector<int> ids;
    for(int j=0;j<(int)keys.size();++j) if(counts[j]) ids.push_back(j);
    sort(ids.begin(),ids.end(),[](int a,int b){
        return positioned[a]!=positioned[b]?positioned[a]>positioned[b]:a<b;
    });
    cout<<"occurring distinct oriented patterns "<<ids.size()
        <<"; top patterns: offsets | normalized masks | positioned masks"<<endl;
    for(int k=0;k<min(35,(int)ids.size());++k){
        int j=ids[k];cout<<"0";
        for(int i=0;i<18;++i) if((keys[j]>>i)&1) cout<<","<<i+1;
        cout<<" | "<<counts[j]<<" | "<<positioned[j]<<"\n";
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    cpp=Path(tmp)/"m.cpp"; exe=Path(tmp)/"m"
    cpp.write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="".join("%d %d %d %d\n"%S for S in banned),text=True,check=True)
```
