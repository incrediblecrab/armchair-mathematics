```python
from pathlib import Path
import shutil, subprocess
from collections import Counter

w = Path("f4classes-1grdy4y9")
if not (w/"search.cpp").is_file():
    print("The prior run's class-search files are not persistent. The independent 81-class incidence certificate from turn 1 remains exact.")
    raise SystemExit

src = (w/"search.cpp").read_text()
prefix = src[:src.index("int main(")]
src = prefix + r'''
struct Test {
 Plan p; M coords;
 Test(const M&m){
  for(int j=0;j<28;j++){
   Plan q=makeplan(m,omega[rng()%omega.size()]);
   if(q.b.n>p.b.n)p=q;
   if(p.b.n==26)break;
  }
  if(p.b.n==26){Basis b;for(int i=0;i<26;i++)b.add(p.val[i],1u<<i);
   for(int i=0;i<26;i++)coords[i]=b.coordinates(id[i]);}
 }
 int transport(const M&m,const M&target,bool justone){
  if(p.b.n!=26)return -1;
  Tab t(target);int cnt=0;
  for(U w:omega){M v,d;v[0]=w;d[0]=dual(w);bool ok=true;
   for(int k=1;k<26&&ok;k++){
    auto [i,j]=p.ex[k];U x=j==-1?t(v[i]):j==-2?sq(v[i]):bracket(v[i],v[j]);
    for(int l=0;l<k;l++)if(__builtin_parity(x&d[l])!=((p.gram[k]>>l)&1)){ok=false;break;}
    v[k]=x;d[k]=dual(x);
   }
   if(!ok)continue;
   M c;for(int i=0;i<26;i++)c[i]=act(v,coords[i]);
   if(mul(c,m)!=mul(target,c))continue;
   for(int i=0;i<26&&ok;i++){if(sq(c[i])!=act(c,sq(id[i])))ok=false;
    for(int j=0;j<i&&ok;j++)if(bracket(c[i],c[j])!=act(c,bc[i][j]))ok=false;}
   if(ok){if(justone)return 1;cnt++;}
  }
  return cnt;
 }
};
struct Cl {M m;Test test;Cl(const M&m):m(m),test(m){}};
map<Key,vector<Cl>> reps;
map<Key,int> tried;
set<Key> fixed_keys;
set<pair<string,int>> low;
L subtotal=0;
void scan(const M&m,const M&n,const string&word,int k,int o,bool pos){
 Key s=key(m,n,o);
 // The number of fixed cosets in EACH graph-related action is a class
 // invariant. In particular a nonzero mark never hides a zero of the same key.
 if(o>4 && tried[s]>40)return;
 if(fixed(m))return;
 s.push_back(fixed(n));
 if(o>4 && tried[s]>=38)return;
 tried[s]++;
 auto&list=reps[s];
 for(auto&c:list){
  if(c.test.p.b.n<26){
   if(pos&&low.size()<40000)low.emplace(word,k);
   return;
  }
  if(c.test.transport(c.m,m,true))return;
 }
 list.emplace_back(m);auto&c=list.back();
 int bound=c.test.transport(m,m,false);
 if(bound>0){if(G%bound)abort();subtotal+=G/bound;}
 else if(pos)low.emplace(word,k);
 cout<<"CL "<<o<<" "<<bound<<" "<<word<<" "<<k<<" subtotal "<<subtotal<<"\n"<<flush;
}
int main(int argc,char**argv){
 init();
 int runs=argc>1?atoi(argv[1]):4000;
 // Sample positive root elements first, so that the small-rank unipotent
 // representatives are already in the standard Sylow 2-subgroup.
 for(int i=0;i<runs;i++){
  M m=id,n=id;string w;
  auto ex=[&](int j){m=mul(m,root[j]);n=mul(n,root[outer[j]]);w+=char('A'+j);};
  bool pos=i<1000||i%5==0;
  if(pos){int cut=1+rng()%5;for(int j:positive)if(rng()%8<(unsigned)cut)ex(j);}
  else for(int j=0;j<60;j++)ex(rng()%48);
  if(w.empty())continue;
  int o=order(m);
  for(int k=1;k<o;k++)if(o%k==0)scan(pw(m,k),pw(n,k),w,k,o/k,pos);
 }
 FILE*f=fopen("positive-low.txt","w");if(!f)abort();
 for(auto&[w,k]:low)fprintf(f,"%s %d\n",w.c_str(),k);fclose(f);
 cout<<"TOTAL "<<subtotal<<" residual "<<D-subtotal<<" positive-low "<<low.size()<<"\n";
}
'''
(w/"refine.cpp").write_text(src)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-march=native","refine.cpp","-o","refine"],cwd=w,check=True)
try:
    with (w/"classes.txt").open("w") as out:
        p=subprocess.run(["./refine","3500"],cwd=w,stdout=out,stderr=subprocess.PIPE,timeout=255)
        print("exit",p.returncode,p.stderr.decode())
except subprocess.TimeoutExpired:
    print("Time limit; completed upper bounds retained.")
lines=(w/"classes.txt").read_text().splitlines()
print("\n".join(lines))
print("Classes by (element order, centralizer upper bound):",
      sorted(Counter(tuple(map(int,s.split()[1:3])) for s in lines if s.startswith("CL ")).items()))
```
