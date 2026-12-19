```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

# Canonical augmentation without storing the potentially large K8 layer.
# An accepted new vertex must occur last in a globally minimum encoding.
# Deleting such a vertex determines one parent isomorphism class.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_set>
using namespace std;
using U=uint64_t;
using Clock=chrono::steady_clock;
const int N=8;
int k,M,B,g,L[N][N],nm,mask[35],split[35],bad[35];
U compat[5][35],full;
long long cnt[9],failed[9],tested;
int ord[N],hist[N]; U best; bool newlast;
Clock::time_point start; double budget; bool stop=false;
ofstream fout;
double elapsed(){return chrono::duration<double>(Clock::now()-start).count();}
bool color(int n,int used,int sp,array<U,N> d){
    if(used==(1<<n)-1)return true;
    int v=-1,sz=99;
    for(int i=0;i<n;i++)if(!(used>>i&1)){
        int s=__builtin_popcountll(d[i]);if(s<sz){sz=s;v=i;}
    }
    U a=d[v];
    while(a){
        int z=__builtin_ctzll(a);a&=a-1;
        if(bad[z]&~sp)continue;
        auto e=d; bool ok=true;
        for(int i=0;i<n;i++)if(i!=v && !(used>>i&1)){
            e[i]&=compat[L[v][i]][z];
            if(!e[i]){ok=false;break;}
        }
        if(ok && color(n,used|(1<<v),sp|split[z],e))return true;
    }
    return false;
}
void canon(int n,int pos,U key){
    if(pos==n){
        if(key<best){best=key;newlast=false;}
        if(key==best && ord[n-1]==n-1)newlast=true;
        return;
    }
    int end=pos+1;
    while(end<n && hist[ord[end]]==hist[ord[pos]])++end;
    do{
        U v=key;
        for(int j=pos;j<end;j++)for(int i=0;i<j;i++)
            v=(v<<2)|(L[ord[i]][ord[j]]-1);
        int remain=n*(n-1)-end*(end-1);
        if((v<<remain)<=best)canon(n,end,v);
    }while(next_permutation(ord+pos,ord+end));
}
void spokes(int n,int j,unordered_set<U>& siblings);
void augment(int n,unordered_set<U>& siblings){
    if((++tested&65535)==0 && elapsed()>budget){stop=true;return;}
    for(int i=0;i<n;i++){
        hist[i]=0;ord[i]=i;
        for(int j=0;j<n;j++)if(i!=j)hist[i]+=1<<(3*(L[i][j]-1));
    }
    if(hist[n-1]!=*max_element(hist,hist+n))return;
    sort(ord,ord+n,[](int a,int b){return hist[a]!=hist[b]?hist[a]<hist[b]:a<b;});
    best=~U(0);newlast=false;canon(n,0,0);
    if(!newlast || !siblings.insert(best).second)return;
    ++cnt[n];
    if(n==8){
        array<U,N> d;d.fill(full);
        if(!color(n,0,0,d)){
            failed[n]++;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)fout.put('0'+L[i][j]);
            fout.put('\n');
        }
    }else{
        unordered_set<U> children;
        spokes(n,0,children);
    }
}
void spokes(int n,int j,unordered_set<U>& siblings){
    if(stop)return;
    if(j==n){augment(n+1,siblings);return;}
    int lo=1,hi=B;
    for(int i=0;i<j;i++){
        int a=L[n][i],b=L[j][i];
        lo=max(lo,abs(a-b));hi=min({hi,a+b,g-a-b});
    }
    for(int p=lo;p<=hi && !stop;p++){
        L[n][j]=L[j][n]=p;spokes(n,j+1,siblings);
    }
}
int main(int argc,char** argv){
    k=atoi(argv[1]);M=2*k+1;B=k+1;g=M+2;budget=atof(argv[2]);
    fout.open(argv[3]); start=Clock::now();
    for(int z=0;z<1<<M;z++)if(__builtin_popcount((unsigned)z)==k)mask[nm++]=z;
    full=(U(1)<<nm)-1;
    for(int i=0;i<nm;i++){
        int z=mask[i],h=0;
        for(int a=0;a<M;a++)for(int b=a+1;b<M;b++,h++){
            if(((z>>a)^(z>>b))&1)split[i]|=1<<h;
            if(!(z>>a&1) && (z>>b&1))bad[i]|=1<<h;
        }
        for(int j=0;j<nm;j++){
            int u=__builtin_popcount((unsigned)(z^mask[j]))/2;
            for(int p=1;p<=B;p++)if(p-1<=u && u<=p)compat[p][i]|=U(1)<<j;
        }
    }
    unordered_set<U> root;augment(1,root);
    cout<<"k="<<k<<" "<<(stop?"PARTIAL":"EXHAUSTIVE")<<" metric classes n=1..8:";
    for(int n=1;n<=8;n++)cout<<" "<<cnt[n];
    cout<<" integral failures K8="<<failed[8]<<" seconds="<<elapsed()<<endl;
}
'''

def verify_failed(k, fname, seconds):
    rows = Path(fname).read_text().splitlines()
    if not rows:
        return
    M = 2*k+1
    V = np.array([[(z>>i)&1 for z in range(256)] for i in range(8)], dtype=np.int64)
    E = np.array([V[i]^V[j] for i,j in it.combinations(range(8),2)])
    F = np.vstack((np.ones(256,dtype=int),V))
    b = np.array([M]+[k]*8)
    A = np.vstack((E,-E))
    certs = []
    solved = []
    unverified = []
    until = time.monotonic()+seconds
    for s in rows:
        if time.monotonic()>until:
            break
        p = np.fromiter(map(int,s),int)
        if any(np.all(2*den*(p-1)<=v) and np.all(v<=2*den*p) for den,v in certs):
            solved.append(s)
            continue
        r = linprog(np.zeros(256),A_ub=A,b_ub=np.r_[2*p,2-2*p],
                    A_eq=F,b_eq=b,bounds=(0,None),method='highs-ds')
        if not r.success:
            unverified.append((s,r.status))
            continue
        q = [Fraction(float(t)).limit_denominator(100000) for t in r.x]
        den = math.lcm(*(t.denominator for t in q))
        x = np.array([int(t*den) for t in q],dtype=object)
        v = E@x
        if not (min(x)>=0 and np.array_equal(F@x,b.astype(object)*den)
                and np.all(v>=2*(p-1).astype(object)*den)
                and np.all(v<=2*p.astype(object)*den)):
            unverified.append((s,"rational reconstruction"))
            continue
        certs.append((den,np.asarray(v,dtype=np.int64) if den<10**14 else v))
        solved.append(s)
        if len(certs)==1:
            print("first verified fractional certificate k",k,"lex p",s,
                  "denominator",den,"nonzero terminal-mask numerators",
                  [(i,int(t)) for i,t in enumerate(x) if t],flush=True)
    print("k",k,"nonintegral full profiles",len(rows),"certified fractional",len(solved),
          "distinct certificates used",len(certs),"unverified",len(unverified),
          "unprocessed",len(rows)-len(solved)-len(unverified),
          "first unresolved",unverified[:5],flush=True)

with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"gen.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-std=c++17","-O3",
                    str(p/"gen.cpp"),"-o",str(p/"gen")],check=True)
    for k,budget in [(2,12),(3,225)]:
        out = str(p/f"failed{k}")
        subprocess.run([str(p/"gen"),str(k),str(budget),out],check=True)
        verify_failed(k,out,20)
```
