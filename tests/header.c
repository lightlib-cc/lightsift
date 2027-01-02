/*
 * The public header alone, as the one #include of a translation unit, so that
 * a header that uses something it doesn't include fails to compile. ninja
 * compiles it in every mode, and ci/headers.sh with each compiler, as C23
 * and as C17.
 */

#include <lightsift/lightsift.h>
