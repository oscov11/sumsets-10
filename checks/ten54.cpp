#include <iostream>
using namespace std;
// Increasing sets anchored at 1. Count every sum by multiplicity.
int freq[120], a[10]={1};
void enumerate(int k,int score){
 if(k*(k+1)/2-score>1)return; // each additional pair contributes at most one new sum
 if(k==10){
  cout<<score;
  for(int x:a)cout<<' '<<x;
  cout<<'\n';return;
 }
 for(int x=a[k-1]+1;x<=56-(9-k);++x){
  a[k]=x; int s=score;
  for(int j=0;j<=k;++j)if(!freq[x+a[j]]++)++s;
  enumerate(k+1,s);
  for(int j=0;j<=k;++j)--freq[x+a[j]];
 }
}
int main(){freq[2]=1; enumerate(1,1);}
