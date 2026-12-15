/* krml header omitted for test repeatability */


#ifndef StaticAssert_H
#define StaticAssert_H

#include "krmllib.h"

static_assert(4U <= 8U, "a word fits in a double word");

int32_t main(void);


#define StaticAssert_H_DEFINED
#endif /* StaticAssert_H */
