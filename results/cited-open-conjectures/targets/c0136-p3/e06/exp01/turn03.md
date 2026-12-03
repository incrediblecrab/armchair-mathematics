```python
from pathlib import Path
from tempfile import mkdtemp
from functools import cache
from fractions import Fraction
from itertools import groupby, product
from math import comb, factorial, prod
import subprocess

M = 5**54
df = [prod(range(1, 2*d+2, 2)) for d in range(62)]

# Independent exact labelled DVV, including a rational check on the apparent hit.
@cache
def exact(g, t):
    n = len(t)
    assert sum(t) == 3*g-3+n and 2*g-2+n > 0
    if n == 1:
        return df[t[0]]
    if g == 0:
        return factorial(n-3)*prod(df[d] for d in t)//prod(factorial(d) for d in t)
    d, r = t[0], t[1:]
    if d == 1:
        return 3*(2*g+n-3)*exact(g, r)
    groups = [(x, len(list(it))) for x,it in groupby(r)]
    val = 0
    for j,m in groups:
        if d+j:
            i = r.index(j)
            val += m*(2*j+1)*exact(g, tuple(sorted(r[:i]+r[i+1:]+(d+j-1,))))
    if d >= 2:
        for a in range(d-1):
            val += 12*g*exact(g-1, tuple(sorted((a,d-2-a)+r)))
        s = 0
        for js in product(*(range(m+1) for _,m in groups)):
            l = tuple(x for (x,m),j in zip(groups,js) for _ in range(j))
            rr = tuple(x for (x,m),j in zip(groups,js) for _ in range(m-j))
            c = prod(comb(m,j) for (x,m),j in zip(groups,js))
            w = sum(l)-len(l)
            for a in range((-w-2)%3, d-1, 3):
                g1 = (a+w+2)//3
                s += (c*comb(g,g1)*exact(g1,tuple(sorted(l+(a,))))*
                      exact(g-g1,tuple(sorted(rr+(d-2-a,)))))
        assert s%2 == 0
        val += s//2
    return val

def integral(g,t):
    return Fraction(exact(g,t),24**g*factorial(g)*prod(df[d] for d in t))

t0 = (2,2,4,8)
i0 = integral(5,t0)
print("Recomputed apparent genus-5 hit:",t0,i0,"N =",exact(5,t0),flush=True)
expected = {5:exact(5,t0)%M}
for g,t,num,den in [
    (10,[2]*5+[23],1397337221,594406696550400000),
    (11,[2]*5+[26],1371572659,57063042868838400000),
    (21,[2]*9+[3,3,23,26],240668304987288186488534304523165930114728977,
     172965726737810729694190703172648960000000000)]:
    z,r = divmod(24**g*factorial(g)*prod(df[d] for d in t)*num,den)
    assert r == 0
    expected[g] = z%M

work = Path(mkdtemp(prefix="dvv5_rankfix_",dir=".")).resolve()
print("Fresh checkpoint directory:",work,flush=True)
src = r"""
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
using L=uint64_t;
constexpr U pow5(int k) {return k?5*pow5(k-1):1;}
constexpr U M=pow5(54), ONE=(-M)%M;
U invM;
inline U add(U x,U y) {U s=x+y; return s>=M?s-M:s;}
inline U high(U x,U y) {
    L a=x,b=x>>64,c=y,d=y>>64;
    U t=U(b)*c+((U(a)*c)>>64);
    return U(b)*d+(t>>64)+((U(a)*d+L(t))>>64);
}
inline U mul(U x,U y) {
    U u=x*y*invM, a=high(x,y), b=high(u,M);
    return a>=b?a-b:M-(b-a);
}
string dec(U x) {
    if(!x) return "0";
    string s;
    while(x) {s.push_back('0'+int(x%10)); x/=10;}
    reverse(s.begin(),s.end()); return s;
}
int P[61][61],A[61][61][61],cnt[61],vd[62];
U small[1024],B[61][61],df[62],inv2,powers[55];
vector<U> V[61],weighted[61];
int W,G,idx,ng,rv[61],rm[61],rest,a,b;
int selected,automatic,equalq,maxK,nLengths[61],nEqual[61],allChecked;
const auto started=chrono::steady_clock::now();
inline int rankof(int& w) {
    int r=0; w=0;
    for(int j=1;j<=W;++j) if(cnt[j]) {
        r+=A[w][j][cnt[j]]; w+=j*cnt[j];
    }
    return r;
}
inline U dil(U x,int w,int baseMarks,int ones) {
    int f=2*(w/3)+baseMarks;
    for(int k=0;k<ones;++k) x=mul(x,small[3*max(1,f+k)]);
    return x;
}
inline U lookup(int zeros,int ones,int positives) {
    int w; int r=rankof(w);
    assert(w%3==zeros && (w<W || r>idx));
    assert(w || zeros || ones || positives);
    return dil(V[w][r],w,positives+zeros,ones);
}
U splits(int i,int wl,int il,int wr,int ir,int nl) {
    if(i==ng) {
        if(wl%3!=(a==0)) return 0;
        assert(wr%3==(b==0) && il<P[wl][wl] && ir<P[wr][wr]);
        U l=weighted[wl][il], r=V[wr][ir];
        if(a==1) l=dil(l,wl,nl,1);
        if(b==1) r=dil(r,wr,rest-nl,1);
        return mul(l,r);
    }
    int v=rv[i],m=rm[i],j0=0,step=1;
    U ans=0;
    if(i==ng-1) {
        int need=((a==0)-wl%3+3)%3;
        if(v%3==0) {if(need) return 0;}
        else {j0=need*(v%3)%3; step=3;}
    }
    for(int j=j0;j<=m;j+=step) {
        U x=splits(i+1,wl+j*v,il+A[wl][v][j],
                   wr+(m-j)*v,ir+A[wr][v][m-j],nl+j);
        if(j && j<m) x=mul(x,B[m][j]);
        ans=add(ans,x);
    }
    return ans;
}
U evaluate(int n,int pivot) {
    int zeros=W%3;
    if(zeros) {
        U ans=0;
        for(int j=pivot;j<=W;++j) if(cnt[j]) {
            int m=cnt[j]--;
            if(j>1) ++cnt[j-1];
            U child=lookup(zeros-1,j==1,n-(j==1));
            if(j>1) --cnt[j-1];
            ++cnt[j];
            ans=add(ans,mul(child,small[m*(2*j+3)]));
        }
        return ans;
    }
    if(n==1) return df[W+1];
    --cnt[pivot]; ng=0; rest=n-1;
    U ans=0;
    for(int j=pivot;j<=W;++j) if(cnt[j]) {
        int m=cnt[j]; rv[ng]=j; rm[ng++]=m;
        --cnt[j]; ++cnt[pivot+j];
        U child=lookup(0,0,n-1);
        --cnt[pivot+j]; ++cnt[j];
        ans=add(ans,mul(child,small[m*(2*j+3)]));
    }
    for(a=0;2*a<=pivot-1;++a) {
        b=pivot-1-a;
        if(a>=2) ++cnt[a-1];
        if(b>=2) ++cnt[b-1];
        U drop=lookup((a==0)+(b==0),(a==1)+(b==1),
                      rest+(a>=2)+(b>=2));
        if(a>=2) --cnt[a-1];
        if(b>=2) --cnt[b-1];
        ans=add(ans,mul(drop,small[12*G*(a==b?1:2)]));
        int l=max(0,a-1),r=max(0,b-1);
        // A nonempty singleton of weight s ranks LAST among partitions of s.
        U split=splits(0,l,l?P[l][l]-1:0,r,r?P[r][r]-1:0,0);
        ans=add(ans,a==b?mul(split,inv2):split);
    }
    ++cnt[pivot];
    return ans;
}
void partition(int left,int largest,int n,int E) {
    if(left) {
        for(int j=min(largest,left);j>=1;--j) {
            ++cnt[j]; partition(left-j,j,n+1,E+vd[j+1]); --cnt[j];
        }
        return;
    }
    U z=evaluate(n,largest);
    V[W][idx--]=z;
    if(W%3) return;
    if((G==5 && n==4 && cnt[1]==2 && cnt[3] && cnt[7]) ||
       (G==10 && n==6 && cnt[1]==5 && cnt[22]) ||
       (G==11 && n==6 && cnt[1]==5 && cnt[25]) ||
       (G==21 && n==13 && cnt[1]==9 && cnt[2]==2 && cnt[22] && cnt[25]))
        cout<<"CHECK "<<G<<" "<<dec(mul(z,1))<<endl;
    int k=E-G/2;
    assert(k<=54);
    ++allChecked;
    if(k>0 && z%powers[k]) {
        cout<<"EXCESS "<<G<<" E "<<E<<" Nmod "<<dec(mul(z,1))<<" exponents";
        for(int j=1;j<=W;++j) for(int s=0;s<cnt[j];++s) cout<<" "<<j+1;
        cout<<endl; exit(7);
    }
    if(G>=12 && (2*G+n-1)%5) return;
    ++selected; ++nLengths[n];
    maxK=max(maxK,k);
    assert(k<54);
    if(k<=0) ++automatic;
    if(k>=0 && z%powers[k+1]) {++equalq; ++nEqual[n];}
}
int main() {
    invM=1; for(int i=0;i<7;++i) invM*=2-M*invM;
    assert(invM*M==1);
    for(int i=0;i<=54;++i) powers[i]=pow5(i);
    for(int i=1;i<1024;++i) small[i]=add(small[i-1],ONE);
    assert(mul(mul(small[777],small[789]),1)==777*789);
    inv2=ONE%2?(ONE+M)/2:ONE/2;
    df[0]=ONE;
    for(int i=1;i<=61;++i) {
        df[i]=mul(df[i-1],small[2*i+1]);
        vd[i]=vd[i-1];
        for(int d=2*i+1;d%5==0;d/=5) ++vd[i];
    }
    for(int i=0;i<=60;++i) {
        B[i][0]=B[i][i]=ONE;
        for(int j=1;j<i;++j) B[i][j]=add(B[i-1][j],B[i-1][j-1]);
        P[0][i]=1;
    }
    for(int j=1;j<=60;++j) for(int w=1;w<=60;++w)
        P[w][j]=P[w][j-1]+(w>=j?P[w-j][j]:0);
    for(int w=0;w<=60;++w) for(int j=1;j<=60;++j)
        for(int k=1;w+j*k<=60;++k)
            A[w][j][k]=A[w][j][k-1]+P[w+j*k][j-1];
    V[0]={ONE};
    for(W=1;W<=60;++W) {
        G=W/3+1;
        string path="weight-"+to_string(W)+".bin";
        V[W].resize(P[W][W]);
        ifstream in(path,ios::binary);
        if(in) {
            in.read((char*)V[W].data(),V[W].size()*sizeof(U));
            assert(in && in.peek()==EOF);
            continue;
        }
        if(W%3==0) {
            for(int w=0;w<W;++w) if(w%3!=2) {
                weighted[w].resize(V[w].size());
                U c=B[G][w/3+1];
                for(size_t j=0;j<V[w].size();++j) weighted[w][j]=mul(c,V[w][j]);
            }
        }
        idx=P[W][W]-1; selected=automatic=equalq=allChecked=0; maxK=-100;
        fill(nLengths,nLengths+61,0); fill(nEqual,nEqual+61,0);
        partition(W,W,0,G/5+G/25);
        assert(idx==-1);
        if(W%3==0) {
            assert(allChecked==P[W][W]);
            constexpr int ref[]={0,0,2,5,7,31,23,130,71,406,218,895,46};
            if(G<=12) assert(equalq==ref[G]);
            cout<<"GENUS "<<G<<" allChecked "<<allChecked<<" candidates "<<selected
                <<" E<=q "<<automatic<<" maxCandidate(E-q) "<<maxK<<" candidateEqual "<<equalq
                <<" allExcess 0 sec "<<chrono::duration<double>(chrono::steady_clock::now()-started).count();
            if(G==21) {
                cout<<" lengths(n:count:equal)";
                for(int n=1;n<=W;++n) if(nLengths[n]) cout<<" "<<n<<":"<<nLengths[n]<<":"<<nEqual[n];
            }
            cout<<endl;
        }
        ofstream out(path+".tmp",ios::binary);
        out.write((char*)V[W].data(),V[W].size()*sizeof(U)); out.close();
        assert(out && rename((path+".tmp").c_str(),path.c_str())==0);
    }
}
"""
(work/"scan.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","scan.cpp","-o","scan"],cwd=work,check=True)
try:
    proc = subprocess.run([str(work/"scan")],cwd=work,stdout=subprocess.PIPE,text=True,timeout=274)
    text = proc.stdout
    rc = proc.returncode
except subprocess.TimeoutExpired as e:
    text = (e.stdout or b"").decode()
    rc = None
print(text,end="",flush=True)
seen = {}
for line in text.splitlines():
    fields = line.split()
    if fields[0] == "CHECK":
        g,z = map(int,fields[1:])
        assert z == expected[g], (g,z,expected[g])
        seen[g] = z
    if fields[0] == "EXCESS":
        h = int(fields[1])
        t = tuple(map(int,fields[fields.index("exponents")+1:]))
        value = integral(h,t)
        assert exact(h,t)%M == int(fields[5])
        d = value.denominator
        e = 0
        while d%5 == 0:
            e += 1
            d //= 5
        assert e>h//2
        print("EXACT CERTIFICATE",h,t,value,"denominator exponent",e,flush=True)
if rc == 0:
    assert seen == expected
    print("All rational cross-checks passed.",flush=True)
elif rc is None:
    print("Resume",work,"highest saved weight",
          max(int(f.stem.split("-")[1]) for f in work.glob("weight-*.bin")),flush=True)
elif rc != 7:
    raise RuntimeError(f"scan exit {rc}")
```
