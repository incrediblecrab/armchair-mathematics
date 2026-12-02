```python
import os, tempfile, subprocess, time, math, sys
from pathlib import Path
from sympy import isprime

w = Path("/tmp/gessel-flanks-5x_zzb7m")
if not w.is_dir():
    w = Path(tempfile.mkdtemp(prefix="gessel-flanks-"))
print("workspace", w, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int B=128, F=2*B;
using Block=array<double,F>;
struct Ring {
    int p;
    double ip;
    int rev[F];
    double tw[2][F], scale;
    double red(double x) const { return x-nearbyint(x*ip)*p; }
    int pw(long long a,int b) const {
        long long s=1;
        for(;b;b>>=1,a=a*a%p) if(b&1) s=s*a%p;
        return s;
    }
    Ring(int prime):p(prime),ip(1.0/prime) {
        if((p-1)%F || p>(1<<23)) abort();
        int g=2; while(pw(g,(p-1)/2)==1) ++g;
        int root=pw(g,(p-1)/F);
        for(int i=0;i<F;i++){
            int t=i,r=0; for(int z=F;z>1;z/=2){ r=2*r+(t&1); t/=2; }
            rev[i]=r;
        }
        for(int s=0;s<2;s++)
            for(int h=1;h<F;h*=2)
                for(int j=0;j<h;j++)
                    tw[s][h+j]=red(pw(root,(s?F-j*F/(2*h):j*F/(2*h))));
        scale=red(pw(F,p-2));
    }
    void fft(Block &a,int s) const {
        for(int i=0;i<F;i++) if(i<rev[i]) swap(a[i],a[rev[i]]);
        for(int h=1;h<F;h*=2)
            for(int l=0;l<F;l+=2*h) {
                #pragma GCC ivdep
                for(int j=0;j<h;j++) {
                    double u=a[l+j],v=red(a[l+h+j]*tw[s][h+j]);
                    a[l+j]=u+v; a[l+h+j]=u-v;
                }
            }
        for(double &x:a) x=red(s?x*scale:x);
    }
};
void run(int prime,int K,const vector<int>& ns){
    Ring R(prime);
    int M=*max_element(ns.begin(),ns.end());
    int blocks=(M+K+B)/B, N=B*blocks;
    // The unrounded frequency dot products, quotient updates, and butterfly
    // products must all stay in the exact-integer range of binary64.
    if(max({3*blocks,B+2,24})*pow(prime*0.5+2,2)>pow(2.,52)) abort();
    vector<double> fac(N+1,1), cur(N), prev(N), q(N);
    for(int i=1;i<=N;i++) fac[i]=R.red(i*fac[i-1]);
    double f=R.pw((int(fac[N])+prime)%prime,prime-2);
    for(int i=N;i>=0;i--){ if(i<N)cur[i]=R.red(f*f); f=R.red(i*f); }
    prev[0]=1;
    vector<Block> old(blocks),C(blocks),A(blocks),D(blocks),Q(blocks);
    old[0].fill(1);
    vector<int> last(ns.size());
    printf("%d",prime);
    for(int k=1;k<=K;k++){
        for(size_t t=0;t<ns.size();t++){
            int n=ns[t];
            int u=int(R.red(R.red(cur[n]*fac[n])*fac[n]));
            printf(" %d",(u-last[t]+2*prime)%prime);
            last[t]=u;
        }
        if(k==K)break;
        for(int b=0;b<blocks;b++){
            for(int j=0;j<B;j++){
                int i=b*B+j; double c=cur[i], d=R.red(c*i);
                C[b][j]=c; D[b][j]=d; A[b][j]=R.red(i*d);
            }
            fill(C[b].begin()+B,C[b].end(),0);
            fill(D[b].begin()+B,D[b].end(),0);
            fill(A[b].begin()+B,A[b].end(),0);
            R.fft(C[b],0); R.fft(D[b],0); R.fft(A[b],0);
        }
        array<double,B> carry{};
        for(int b=0;b<blocks;b++){
            Block g{};
            for(int i=0;i<=b;i++){
                int j=b-i;
                for(int v=0;v<F;v++)
                    g[v]+=C[i][v]*A[j][v]-D[i][v]*D[j][v];
                if(i)
                    for(int v=0;v<F;v++)g[v]-=old[i][v]*Q[j][v];
            }
            for(double &x:g)x=R.red(x);
            R.fft(g,1);
            for(int j=0;j<B;j++)g[j]+=carry[j];
            // Solve prev * q = cur * E^2(cur) - E(cur)^2, E=z*d/dz.
            // q=z*next. The low block of prev has constant coefficient one.
            for(int j=0;j<B;j++){
                double v=R.red(g[j]); q[b*B+j]=Q[b][j]=v;
                for(int h=1;h<B;h++) g[j+h]-=prev[h]*v;
            }
            for(int j=0;j<B;j++)carry[j]=R.red(g[B+j]);
            fill(Q[b].begin()+B,Q[b].end(),0); R.fft(Q[b],0);
        }
        if(q[0]!=0 || q[1]!=1)abort();
        old.swap(C); prev.swap(cur);
        copy(q.begin()+1,q.end(),cur.begin()); cur.back()=0;
    }
    puts(""); fflush(stdout);
}
int main(int argc,char**argv){
    int K=atoi(argv[1]); vector<int> ns;
    for(int i=2;i<argc;i++)ns.push_back(atoi(argv[i]));
    int p; while(scanf("%d",&p)==1)run(p,K,ns);
}
'''
(w/"flank.cc").write_text(src)
exe = str(w/"flank")
subprocess.run(["c++","-std=c++17","-O3","-march=native","-fno-math-errno",
                str(w/"flank.cc"),"-o",exe],check=True)
driver = r'''
import math,time,subprocess
from pathlib import Path
from sympy import isprime
def primes_for(ns):
    f=math.factorial(max(ns)); M=1; ps=[]
    for p in range(2**23-255,2*max(ns),-256):
        if isprime(p):
            ps.append(p); M*=p
            if M>f: return ps
    raise ArithmeticError("not enough primes")
def compute(w,tag,ns,K,seconds):
    ps=primes_for(ns)
    path=w/(tag+".dat")
    seen=set()
    if path.exists():
        for l in path.read_bytes().splitlines():
            v=l.split(); assert len(v)==1+K*len(ns)
            seen.add(int(v[0]))
    todo=[p for p in ps if p not in seen]
    start=time.monotonic(); batch=1
    while todo and time.monotonic()-start<seconds:
        t=time.monotonic(); chunk=todo[:batch]
        raw=subprocess.check_output([str(w/"flank"),str(K),*map(str,ns)],
                                    input=(" ".join(map(str,chunk))+"\n").encode())
        assert len(raw.splitlines())==len(chunk)
        with path.open("ab") as f: f.write(raw)
        del todo[:len(chunk)]
        elapsed=time.monotonic()-t
        if batch==1: print(tag,"seconds/prime",round(elapsed,4),flush=True)
        batch=max(2,min(64,int(3*len(chunk)/max(elapsed,.001))))
    print(tag,"completed",len(ps)-len(todo),"of",len(ps),"in",round(time.monotonic()-start,2),flush=True)
    return not todo
def finish(w,tag,ns,K,targets):
    M=1; acc=[[0]*K for n in ns]; primes=set()
    for line in (w/(tag+".dat")).read_bytes().splitlines():
        p,*v=map(int,line.split()); assert p not in primes and len(v)==K*len(ns)
        primes.add(p); inv=pow(M,-1,p)
        for t,n in enumerate(ns):
            for i in range(K):
                a=acc[t][i]
                acc[t][i]=a+M*((v[i*len(ns)+t]-a)*inv%p)
        M*=p
    assert M>math.factorial(max(ns))
    print("CRT",len(primes),"primes; modulus bits",M.bit_length(),flush=True)
    for n,row,spec in zip(ns,acc,targets):
        assert all(0<a<=math.factorial(n) for a in row)
        for centers,T in spec:
            lo=min(centers)-T-1; hi=max(centers)+T+1
            a=row[lo-1:hi]; live=set(centers); history={k:[] for k in centers}
            for j in range(T+1):
                if min(a)<=0:
                    i=next(i for i,v in enumerate(a) if v<=0)
                    print("nonpositive",n,j,lo+i,"hex",hex(a[i]),flush=True)
                    if a[i]<0:return
                    raise ArithmeticError("zero encountered")
                for k in sorted(live):
                    i=k-lo; b=a[i-1]*a[i+1]; c=a[i]**2
                    history[k].append(10**12*b//c)
                    if 8*b<=3*c: live.remove(k)
                if not live: break
                a=[x*x-y*z for y,x,z in zip(a,a[1:],a[2:])]; lo+=1
                if j==T and min(a)<0:
                    i=min(range(len(a)),key=a.__getitem__)
                    print("negative",n,j+1,lo+i,"hex",hex(a[i]),flush=True);return
            for k in centers:
                print("q floors 1e12",n,k,history[k],"cross",None if k in live else len(history[k])-1,flush=True)
'''
(w/"driver.py").write_text(driver)
exec(driver)
small=[1314,1324]
chk=list(map(int,subprocess.check_output([exe,"96",*map(str,small)],input=b"65537\n").split()))[1:]
assert [chk[(k-1)*2+t] for t,ks in enumerate([[66,67,78,79],[62,63,82,83]]) for k in ks]==[47868,6891,12511,62912,54555,49488,6566,49837]
start=time.monotonic()
if compute(w,"small",small,96,180):
    finish(w,"small",small,96,[[([66,67,78,79],12)],[([62,63,82,83],12)]])
    big=[4096,4112,4128,4144]
    compute(w,"phase",big,154,max(0,245-(time.monotonic()-start)))
```
