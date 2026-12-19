```python
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from sympy import primerange

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Word=basic_string<unsigned char>; // digit = D+1
struct V { int x,y; };
V add(V a,V b,int p){return {(a.x+b.x)%p,(a.y+b.y)%p};}
V sub(V a,V b,int p){return {(a.x-b.x+p)%p,(a.y-b.y+p)%p};}
bool prime(int p){if(p<2)return false;for(int d=2;d*d<=p;d++)if(p%d==0)return false;return true;}
vector<V> weights(int n,int h,int p){
    vector<int> inv(h+2,1);vector<V> C;
    for(int u=2;u<=h+1;u++)inv[u]=p-int(int64_t(p/u)*inv[p%u]%p);
    int b=1;
    for(int u=0;u<=h;u++){
        int x=(h-2*u+p)%p;
        int a=int64_t(b)*((n&1)?1:x)%p;
        if((u&1)&&a)a=p-a;
        C.push_back({a,int(int64_t(a)*x%p*x%p)});
        if(u<h)b=int64_t(b)*(h-u)%p*inv[u+1]%p;
    }
    return C;
}
V signature(const Word& w,const vector<V>& C,int p,int len){
    V s{0,0};
    for(int i=0;i<len;i++){
        if(w[i]==0)s=sub(s,C[i],p);
        if(w[i]==2)s=add(s,C[i],p);
    }
    return s;
}
vector<Word> templates(int n,int d){
    vector<Word> w{Word(d,0),Word(d,1)};
    if(!(n&1)){Word a(d,0);for(int i=1;i<d;i+=2)a[i]=2;w.push_back(a);}
    sort(w.begin(),w.end());return w;
}
vector<V> table(const vector<V>& C,int start,int d,int p){
    int m=1;for(int i=0;i<d;i++)m*=3;
    vector<V> a(m);m=1;
    for(int i=0;i<d;i++){
        for(int k=0;k<m;k++){
            V s=a[k];
            a[k]=sub(s,C[start+i],p);
            a[k+m]=s;
            a[k+2*m]=add(s,C[start+i],p);
        }
        m*=3;
    }
    return a;
}
vector<Word> extend(const vector<Word>& states,const vector<V>& C,int p){
    int old=states.at(0).size(),g=C.size()-old;
    if(g<0||g>22)throw runtime_error("unhandled gap");
    int a=(g+1)/2,b=g-a;
    auto A=table(C,old,a,p), B=table(C,old+a,b,p);
    int size=1;while(size<int(A.size()))size*=2;
    vector<int> head(size,-1),link(A.size()),key(A.size());
    for(int u=0;u<int(A.size());u++){
        int z=A[u].x*p+A[u].y; key[u]=z;
        link[u]=head[z&(size-1)];head[z&(size-1)]=u;
    }
    vector<Word> out;
    for(auto &w:states){
        auto t=sub({0,0},signature(w,C,p,old),p);
        for(int v=0;v<int(B.size());v++){
            auto s=sub(t,B[v],p);
            int z=s.x*p+s.y;
            for(int u=head[z&(size-1)];u>=0;u=link[u])if(key[u]==z){
                Word x=w;
                int i=u,j=v;
                for(int d=0;d<a;d++){x.push_back(i%3);i/=3;}
                for(int d=0;d<b;d++){x.push_back(j%3);j/=3;}
                out.push_back(move(x));
                if(out.size()>80000)throw runtime_error("state cap, not an exclusion");
            }
        }
    }
    return out;
}
void run(int n){
    // Turn 5 counted exactly this many end states at p=6733.
    // Certify membership of each distinct template at *all* prior primes.
    auto E=templates(n,n-6733+1);
    for(int p=n-3;p>=6733;p--)if(prime(p)){
        int h=n-p;
        auto C=weights(n,h,p);
        for(auto &w:E){auto s=signature(w,C,p,h+1);if(s.x||s.y)throw runtime_error("end seed");}
    }
    int length=E.front().size(),lastp=6733,peak=0;
    for(int p=6732;p>=6521;p--)if(prime(p)){
        E=extend(E,weights(n,n-p,p),p);
        peak=max(peak,int(E.size()));
        sort(E.begin(),E.end());
        if(E==templates(n,n-p+1)){length=n-p+1;lastp=p;}
        if(p<=6599)cout<<"end "<<n<<" "<<p<<" "<<E.size()<<endl;
    }
    cout<<"last template end "<<n<<" "<<lastp<<" width "<<length<<" peak "<<peak<<endl;
    auto T=templates(n,length);
    auto checkrhs=[&](int p){
        int h=n-2*p;
        if(h>=length)return false;
        auto C=weights(n,h,p);
        for(auto &w:T){
            auto s=signature(w,C,p,h+1);
            if(s.x||s.y)throw runtime_error("nonzero end RHS");
        }
        return true;
    };
    int d=(n-2*4079+1)/2;
    vector<Word> S{Word(d,1)};
    int lastzero=4079,cpeak=1;
    for(int p=4078;p>=3299;p--)if(prime(p)){
        if(!checkrhs(p))break;
        int h=n-2*p;
        auto C=weights(n,h,p);
        C.resize((h+1)/2);reverse(C.begin(),C.end());
        S=extend(S,C,p);
        cpeak=max(cpeak,int(S.size()));
        if(S.size()==1&&S[0]==Word(C.size(),1))lastzero=p;
    }
    // A branch whose largest index is t need only wait until k=p-1:
    // all unassigned terms outside the known ends then vanish modulo p.
    int minp=lastzero;
    for(int p=lastzero;p>=3200;p--)if(prime(p)){
        if(!checkrhs(p))break;
        minp=p;
    }
    cout<<"CERT "<<n<<" "<<lastzero<<" "<<minp<<" "<<cpeak<<endl;
}
int main(){for(int n:{8247,8252,8253})run(n);}
'''
with TemporaryDirectory() as d:
    src=Path(d)/'s.cpp'
    src.write_text(cpp)
    exe=Path(d)/'s'
    subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    res=subprocess.run([str(exe)],stdout=subprocess.PIPE,text=True,timeout=200)
    print(res.stdout,flush=True)
    res.check_returncode()
certs=[list(map(int,l.split()[1:])) for l in res.stdout.splitlines() if l.startswith("CERT ")]

def largest(n,stop,minp):
    j=1-n%2
    P=[0]; Q=[0]; W=[]; V=[]; B=1
    bounds=[]; roots=[]
    for k in range(stop):
        x=n-2*k
        w=B*x**j
        W.append(w);V.append(w*x*x)
        P.append(P[-1]+w);Q.append(Q[-1]+V[-1])
        def radius(a,i):
            c=(x+2*a)**2
            cut=min(i,max(0,k-a+1))
            return c,(Q[cut]-c*P[cut])+(c*(P[i]-P[cut])-(Q[i]-Q[cut]))
        if not any(w*(c-x*x)>r for c,r in (radius(a,k) for a in range(1,10))):
            roots.append(k)
        bounds.append([radius(a,k+1) for a in (0,1,2,3,4,6,9,15)])
        B=B*(n-k)//(k+1)
    primes=set(map(int,primerange(minp,stop+1)))
    print("largest",n,"dominance exclusions",stop-len(roots),"remaining",roots[:1],roots[-1:],len(roots),flush=True)
    unfinished=[]; total=0; modular=0; leaf=0; maxdepth=0
    for t in roots:
        stack=[(t-1,W[t],V[t])]
        count=0
        # The sign of the largest term can be set positive in these homogeneous tests.
        while stack and count<30000:
            k,s,v=stack.pop()
            count+=1
            maxdepth=max(maxdepth,t-k)
            if k+1 in primes and (s%(k+1) or v%(k+1)):
                modular+=1
                continue
            if k<0:
                if s==0 and v==0: leaf+=1
                continue
            if abs(s)>P[k+1] or any(abs(c*s-v)>r for c,r in bounds[k]):
                continue
            if t-k>=150:
                unfinished.append((t,"depth"));break
            stack.extend(((k-1,s-W[k],v-V[k]),(k-1,s,v),(k-1,s+W[k],v+V[k])))
        if count==30000 and stack: unfinished.append((t,"nodes"))
        total+=count
    print("DFS",n,"nodes",total,"modular prunes",modular,"max depth",maxdepth,
          "moment-zero leaves",leaf,"unfinished",unfinished,flush=True)
for n,stop,minp,peak in certs:
    largest(n,stop,minp)
```
