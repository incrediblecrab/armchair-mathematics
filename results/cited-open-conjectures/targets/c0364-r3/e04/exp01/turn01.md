```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import math
import shutil
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

# Enumerate all LR words of each skew shape, grouping by content. In "count"
# mode enumerate just one specified content, without the base-size packing.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Point = array<signed char,21>;
struct Bin { int count=0; array<Point,3> p; };
struct Cell { int row,above,right; };
int n,nu[6],la[6],cap_[6],used[6];
Point x{};
vector<Cell> cells;
vector<int> letters;
unordered_map<int,Bin> bins;
uint64_t positive=0,three=0,collinear=0,answer=0;
void prepare(){
    cells.clear();
    int start[6];
    for(int i=0;i<n;++i){
        start[i]=(int)cells.size();
        for(int c=nu[i];c>la[i];--c){
            int above=(i && c>la[i-1]) ? start[i-1]+nu[i-1]-c : -1;
            int right=c==nu[i] ? -1 : (int)cells.size()-1;
            cells.push_back({i,above,right});
        }
    }
    letters.resize(cells.size());
}
template<bool fixed> void words(int t,int key){
    if(t==(int)cells.size()){
        if constexpr(fixed){
            if(answer==numeric_limits<uint64_t>::max()) throw overflow_error("count");
            ++answer;
        }else{
            Bin &b=bins[key];
            if(b.count<3) b.p[b.count]=x;
            if(b.count<4) ++b.count;
        }
        return;
    }
    auto [i,above,right]=cells[t];
    int lo=above<0 ? 0 : letters[above]+1;
    int hi=right<0 ? i : letters[right];
    for(int j=lo;j<=hi;++j){
        if(j && used[j]>=used[j-1]) continue;
        if constexpr(fixed) if(used[j]>=cap_[j]) continue;
        letters[t]=j; ++used[j];
        if constexpr(fixed) words<true>(t+1,0);
        else{
            int a=i*(i+1)/2+j;
            ++x[a]; words<false>(t+1,key+(1<<(5*j))); --x[a];
        }
        --used[j];
    }
}
void shape(){
    prepare(); bins.clear(); words<false>(0,0);
    positive+=bins.size();
    int D=n*(n+1)/2;
    for(auto &kv:bins){
        if(kv.second.count!=3) continue;
        ++three;
        auto p=kv.second.p;
        sort(p.begin(),p.end());
        int k=0; while(k<D && p[0][k]==p[1][k]) ++k;
        if(k==D) throw logic_error("duplicate tableau");
        bool line=true;
        for(int j=0;j<D;++j)
            if((p[1][j]-p[0][j])*(p[2][k]-p[0][k])
                !=(p[2][j]-p[0][j])*(p[1][k]-p[0][k])) line=false;
        if(!line) continue;
        ++collinear;
        for(int j=0;j<D;++j)
            if(p[0][j]+p[2][j]!=2*p[1][j]) throw logic_error("midpoint");
        for(int j=0;j<n;++j) cout.put(char(la[j]));
        for(int j=0;j<n;++j) cout.put(char((kv.first>>(5*j))&31));
        for(int j=0;j<n;++j) cout.put(char(nu[j]));
        for(int j=0;j<D;++j) cout.put(char(p[1][j]));
        for(int j=0;j<D;++j) cout.put(char(p[2][j]-p[1][j]));
    }
}
void inner(int i,int last){
    if(i==n){shape();return;}
    for(int v=0;v<=min(last,nu[i]);++v){la[i]=v;inner(i+1,v);}
}
void outer(int i,int last,int left){
    if(i==n){inner(0,26);return;}
    for(int v=1;v<=min(last,left-(n-i-1));++v){nu[i]=v;outer(i+1,v,left-v);}
}
int main(int argc,char **argv){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    if(string(argv[1])=="count"){
        int m;
        while(cin>>n>>m){
            for(int *arr: {la,cap_,nu})
                for(int j=0;j<n;++j){cin>>arr[j];arr[j]*=m;}
            prepare(); answer=0; words<true>(0,0); cout<<answer<<'\n';
        }
    }else{
        n=atoi(argv[1]); outer(0,26,26);
        cerr<<positive<<" "<<three<<" "<<collinear;
    }
}
"""

def exact_rank(rows, d):
    piv = {}
    for row in rows:
        r = row
        for j in range(d):
            a = r[j]
            if not a:
                continue
            if j not in piv:
                piv[j] = r
                break
            s = piv[j]
            r = [s[j]*x-a*y for x,y in zip(r,s)]
            g = math.gcd(*r)
            if g > 1:
                r = [x//g for x in r]
    return len(piv)

def integer_ray(v):
    f = [Fraction(float(t)).limit_denominator(10**6) for t in v]
    L = math.lcm(*(t.denominator for t in f))
    return [int(t*L) for t in f]

def tangent(A, d):
    # Floating simplex only proposes certificates; all acceptance tests,
    # including the upper bound on the LP optimum, use exact integers.
    m = len(A)
    if not m:
        return d, [], [], []
    res = linprog([0]*d+[-1]*m, A_ub=np.c_[np.array(A), np.eye(m)],
                  b_ub=np.zeros(m), bounds=[(None,None)]*d+[(0,1)]*m,
                  method="highs-ds")
    if not res.success:
        raise ArithmeticError(res.message)
    h = integer_ray(res.x[:d])
    y = integer_ray(-res.ineqlin.marginals)
    dots = [sum(a*b for a,b in zip(row,h)) for row in A]
    assert all(t <= 0 for t in dots)
    assert all((w > 0 if t == 0 else w == 0) for w,t in zip(y,dots))
    assert all(sum(w*row[j] for w,row in zip(y,A)) == 0 for j in range(d))
    # Positive y forces its row tight in EVERY feasible direction. All other
    # rows have integer slack >=1 at h, simultaneously attaining their z cap.
    forced = [row for row,t in zip(A,dots) if t == 0]
    return d-exact_rank(forced,d), h, y, dots

def system(n):
    D = n*(n+1)//2
    ix = lambda i,j: i*(i+1)//2+j
    free = [(i,j) for i in range(1,n-1) for j in range(1,i+1)]
    B = np.zeros((D,len(free)),dtype=np.int16)
    for k,(i,j) in enumerate(free):
        B[ix(i,j),k] = B[ix(n-1,0),k] = 1
        B[ix(i,0),k] = B[ix(n-1,j),k] = -1
    G, names, gaps = [], [], []
    def add(name, terms, gap=None):
        row = np.zeros(D,dtype=np.int16)
        for i,j,c in terms:
            row[ix(i,j)] += c
        G.append(row); names.append(name); gaps.append(gap)
    for i in range(n):
        for j in range(i+1):
            add(("nonneg",i+1,j+1),[(i,j,-1)])
    for i in range(1,n):
        for j in range(i+1):
            add(("column",i+1,j+1),
                [(i,k,1) for k in range(j+1)]+[(i-1,k,-1) for k in range(j)],i)
        for j in range(1,i+1):
            add(("word",i+1,j+1),
                [(k,j,1) for k in range(j,i+1)]+[(k,j-1,-1) for k in range(j-1,i)])
    return B, np.array(G), names, gaps

def run(exe):
    exceptional = []
    for n in (5,6):
        r = subprocess.run([exe,str(n)],capture_output=True,check=True)
        D = n*(n+1)//2
        rec = np.frombuffer(r.stdout,dtype=np.int8).reshape(-1,3*n+2*D).astype(np.int16)
        stats = tuple(map(int,r.stderr.split()))
        assert stats[2] == len(rec)
        print("n, positive, base-three, collinear:",n,*stats,flush=True)
        la,mu,nu,mid,u = np.split(rec,[n,2*n,3*n,3*n+D],axis=1)
        B,G,names,gaps = system(n)
        d = B.shape[1]
        freeix = [i*(i+1)//2+j for i in range(1,n-1) for j in range(1,i+1)]
        assert np.array_equal(u[:,freeix] @ B.T,u)
        assert np.all(np.gcd.reduce(abs(u),axis=1)==1)
        sl = -(mid @ G.T)
        for k,i in enumerate(gaps):
            if i is not None:
                sl[:,k] += la[:,i-1]-la[:,i]
        slope = u @ G.T
        assert np.all(sl >= abs(slope))
        cutp = (slope>0)&(slope==sl)
        cutm = (slope<0)&(-slope==sl)
        endpoints = cutp.any(axis=1)&cutm.any(axis=1)

        # Collapse identical oriented primitive tangent normals; their z's
        # can be positive together or not at all. Zero normals force z=0.
        classes = {}
        for j,row in enumerate((G @ B).tolist()):
            g = math.gcd(*row)
            if g:
                classes.setdefault(tuple(x//g for x in row),[]).append(j)
        keys = list(classes)
        tight = np.column_stack([(sl[:,js]==0).any(axis=1) for js in classes.values()])
        patterns,inv = np.unique(np.packbits(tight,axis=1),axis=0,return_inverse=True)
        inv = inv.ravel()
        dims = []
        for pat in patterns:
            A = [a for a,t in zip(keys,np.unpackbits(pat)) if t]
            dims.append(tangent(A,d)[0])
        dim = np.array(dims)[inv]
        assert np.all(dim>=1)
        print("tight patterns:",len(patterns),"dimension histogram:",dict(Counter(dim.tolist())),
              "dimension-one exact endpoint pairs:",int(np.sum((dim==1)&endpoints)),flush=True)
        good = np.flatnonzero((dim==1)&endpoints)
        if len(good):
            k = min(good,key=lambda k:(int(nu[k].sum()),tuple(rec[k])))
            A = [a for a,t in zip(keys,tight[k]) if t]
            _,h,y,dots = tangent(A,d)
            print("segment specimen [lambda,mu,nu,mid,primitive step]:",
                  [a[k].tolist() for a in (la,mu,nu,mid,u)])
            print("endpoint cuts (-,+):",names[np.flatnonzero(cutm[k])[0]],
                  names[np.flatnonzero(cutp[k])[0]])
            print("strict dual [(primitive free-coordinate normal, multiplier)]:",
                  [(a,w) for a,w in zip(A,y) if w],flush=True)

        for k in np.flatnonzero((dim!=1)|~endpoints):
            case = tuple(tuple(map(int,a[k])) for a in (la,mu,nu,mid,u))
            exceptional.append((n,int(dim[k]),case))
            if dim[k]==1:
                bounds = [min(Fraction(int(s),sg*int(v)) for s,v in zip(sl[k],slope[k]) if sg*v>0)
                          for sg in (-1,1)]
                print("nonstandard segment, distances from middle:",case,bounds,flush=True)
    if not exceptional:
        print("All 33162 classified." if stats[2]==12628 and len(good)==12628
              else "No exceptional cases in enumerated range.")
        return
    print("Non-segment classifications requiring stretched counts:",len(exceptional),flush=True)
    def direct(queries):
        text = "".join(" ".join(map(str,(n,m,*c[0],*c[1],*c[2])))+"\n" for n,m,c in queries)
        out = subprocess.run([exe,"count"],input=text,text=True,capture_output=True,check=True)
        vals = list(map(int,out.stdout.split()))
        assert len(vals)==len(queries)
        return vals
    hist = Counter()
    printed = set()
    for start in range(0,len(exceptional),128):
        batch = exceptional[start:start+128]
        qs = [(n,m,c) for n,d,c in batch for m in range(2,max(2,d)+1)]
        vals = iter(direct(qs))
        for n,d,c in batch:
            seq = [1,3]+[next(vals) for m in range(2,max(2,d)+1)]
            hist[n,d,tuple(seq)] += 1
            if (n,d,tuple(seq)) not in printed:
                print("representative [lambda,mu,nu,mid,step], dimension, counts:",c,d,seq,flush=True)
                printed.add((n,d,tuple(seq)))
            delta = seq[:d+1]
            coeff = []
            while delta:
                coeff.append(delta[0])
                delta = [v-u for u,v in zip(delta,delta[1:])]
            def C(m):
                return sum(a*math.comb(m,j) for j,a in enumerate(coeff) if j<=m)
            if coeff not in ([1,2],[1,2,1]):
                m = 2
                while C(m) in (2*m+1, math.comb(m+2,2)):
                    m += 1
                check, = direct([(n,m,c)])
                assert check == C(m)
                print("COUNTEREXAMPLE:",c,"dimension",d,"Newton coefficients",coeff,
                      "M",m,"direct LR count",check,"predictions",2*m+1,math.comb(m+2,2),flush=True)
                return
    print("exact stretched-count histogram:",dict(hist),flush=True)

with tempfile.TemporaryDirectory() as work:
    compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    if compiler is None:
        print("No C++ compiler; enumeration needs a Python implementation.")
    else:
        source = Path(work)/"lr.cpp"
        source.write_text(src)
        exe = str(Path(work)/"lr")
        subprocess.run([compiler,"-std=c++17","-O2",str(source),"-o",exe],check=True)
        run(exe)
```
